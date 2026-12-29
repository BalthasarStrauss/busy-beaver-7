(* BSIM7_6595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199027902089526 ops=129904719 p=12 *)
Lemma bsim_6595_00 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0LD_1RE0RA_1LB0RF_0LG1RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 129904735). vm_cast_no_check (eq_refl (Some true)). Qed.
