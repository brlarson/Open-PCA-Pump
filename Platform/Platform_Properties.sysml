//Platform_Properties.sysml
//converted from artifact-open-pca-aadl/AADL-workspace/Medical_Device_Platform/property sets/
//Platform_Properties.aadl

package Platform_Properties {
  doc
  /*
   * The properties below can be attached to Platform AADL platform modeling elements to direct
   * the Platform Deployment and Configuration Tool.  These properties were designed to support a
   * target environment with the Xen Hypervisor and ZeroMQ, a distributed messaging framework.
   * This is not a general set of properties.  It is a sufficient set of properties to support
   * the generation of the configuration of the Platform Phase 1 Demonstration.  In the future
   * this will be generalised to handle other targets such as SeL4.  With additions for Genode
   * configuration generation.
   *
   * Changes from Platform_Properties.aadl:  a property definition is an attribute without a
   * value, its doc naming what it applies to;  a property constant or default is an attribute
   * with its value.
   */
  private import ScalarValues::*;

  // general purpose identification

  attribute Name : String {
    doc /* applies to virtual processor, process, virtual bus, system, thread, port */ }
  attribute UUID : String {
    doc /* Universally Unique Identifier (UUID) for the Xen Domain or Virtual Network;  applies
      * to virtual processor, virtual bus */ }

  // OS configuration

  attribute OS : String { doc /* applies to virtual processor */ }
  attribute Memory_MB : Integer { doc /* applies to virtual processor */ }
  attribute CPU_Cores : Integer { doc /* applies to virtual processor */ }

  // network configuration

  attribute IPv4_Address : String { doc /* applies to virtual bus, port, feature group */ }
  attribute IPv4_Netmask : String { doc /* applies to virtual bus, port, feature group */ }
  attribute MAC : String { doc /* applies to port */ }

  // logical communication (channel) configuration:  ZeroMQ channels

  attribute Channel_Type : String { doc /* applies to port, feature group */ }
  attribute Channel_Protocol : String { doc /* applies to port, feature group */ }
  attribute Channel_Port : String { doc /* applies to port, feature group */ }
  attribute Channel_Port_Name : String { doc /* applies to port, feature group */ }

  // misc

  attribute Pin : String {
    doc /* mnemonic of a physical hardware pin corresponding to a port;  applies to port */ }

  // device driver

  attribute Number_Of_Device_Drivers : Integer = 3 {
    doc /* used as array dimension so must be a property constant;  change this value to the
      * number of devices/drivers in your system */ }

  // general purpose input/output (GPIO)

  attribute Maximum_GPIO_Pins : Integer = 16 {
    doc /* number of GPIO pins on the board;  applies to thread (CPAL::GPIO_Control) */ }
  attribute GPIO_Input_Output : String = "UUUUUUUUUUUUUUUU" {
    doc /* whether pin is input or output (not both):  input (I), output (O), unused (U);
      * applies to thread */ }
  attribute GPIO_Active_Level : String = "UUUUUUUUUUUUUUUU" {
    doc /* whether high or low voltage on pin is a "1":  active high (H), low (L), or
      * unused (U);  applies to thread */ }
  attribute GPIO_Irq_Trigger : String = "UUUUUUUUUUUUUUUU" {
    doc /* what value/change of voltage on pin causes event to be issued:  low (L), high (H),
      * falling (F), rising (R), both (B), unused (U);  applies to thread */ }
}
