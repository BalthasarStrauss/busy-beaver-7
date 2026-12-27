(* BSIM7_7609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155778363097851 ops=25856709 p=12 *)
Lemma bsim_7609_00 : halts (TM_from_str "1RB0RF_0RC0LA_1RD0RA_1LE1RA_0LA0LD_0LD0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25856725). vm_cast_no_check (eq_refl (Some true)). Qed.
