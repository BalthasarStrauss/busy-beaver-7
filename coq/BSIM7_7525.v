(* BSIM7_7525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49100477429925 ops=23599659 p=12 *)
Lemma bsim_7525_00 : halts (TM_from_str "1RB1LB_0LC0RD_1LE1LA_0LC1RF_0LG1LA_1RD0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23599675). vm_cast_no_check (eq_refl (Some true)). Qed.
