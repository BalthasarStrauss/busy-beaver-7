(* BSIM7_12892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92780863550089 ops=35992758 p=4 *)
Lemma bsim_12892_00 : halts (TM_from_str "1RB0RD_1LC0LD_0LA1RA_1RE1LG_0LF0RA_0LB1LE_0RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35992774). vm_cast_no_check (eq_refl (Some true)). Qed.
