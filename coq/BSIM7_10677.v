(* BSIM7_10677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71378249423709 ops=40411892 p=12 *)
Lemma bsim_10677_00 : halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE0LD_1RA0LF_1RF1RG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40411908). vm_cast_no_check (eq_refl (Some true)). Qed.
