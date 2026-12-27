(* BSIM7_10176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3340599276685 ops=37909314 p=8 *)
Lemma bsim_10176_00 : halts (TM_from_str "1RB---_1LC0RD_0LD0LB_0RE0LB_1RF1LF_0RG1RA_1RB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37909330). vm_cast_no_check (eq_refl (Some true)). Qed.
