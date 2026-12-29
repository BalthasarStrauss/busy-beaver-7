(* BSIM7_12297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936689047434 ops=25795549 p=12 *)
Lemma bsim_12297_00 : halts (TM_from_str "1RB---_0RC0LE_1LD0RD_1LE0RG_1RC0LF_1LB0LF_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25795565). vm_cast_no_check (eq_refl (Some true)). Qed.
