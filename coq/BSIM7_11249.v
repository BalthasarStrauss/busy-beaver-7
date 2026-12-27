(* BSIM7_11249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246291183458517 ops=46711935 p=12 *)
Lemma bsim_11249_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0RB1LE_1LC0LF_1RA0LE_0LG1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46711951). vm_cast_no_check (eq_refl (Some true)). Qed.
