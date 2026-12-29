(* BSIM7_4028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109247850806022 ops=40323135 p=12 *)
Lemma bsim_4028_00 : halts (TM_from_str "1RB0RA_1LC1LE_0LD0RD_1RA1LB_0LG1RF_---0LC_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40323151). vm_cast_no_check (eq_refl (Some true)). Qed.
