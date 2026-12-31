(* BSIM7_17659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553292435740 ops=24047581 p=8 *)
Lemma bsim_17659_00 : halts (TM_from_str "1RB0RB_1LC0RF_0LD1LB_0LE0LG_1RA1RF_0RG1RA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24047597). vm_cast_no_check (eq_refl (Some true)). Qed.
