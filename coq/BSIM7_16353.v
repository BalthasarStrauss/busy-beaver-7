(* BSIM7_16353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18381314162693 ops=21499440 p=12 *)
Lemma bsim_16353_00 : halts (TM_from_str "1RB1RE_0RC1RA_1LD0LG_0RA0LC_1LF0RB_---1LC_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21499456). vm_cast_no_check (eq_refl (Some true)). Qed.
