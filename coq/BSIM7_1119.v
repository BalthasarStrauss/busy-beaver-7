(* BSIM7_1119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18490057590784 ops=20995983 p=12 *)
Lemma bsim_1119_00 : halts (TM_from_str "1RB1LF_1RC1RB_1LD0RB_1RC1RE_1LG1LA_0LC0LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20995999). vm_cast_no_check (eq_refl (Some true)). Qed.
