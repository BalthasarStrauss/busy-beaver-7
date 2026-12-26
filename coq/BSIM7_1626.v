(* BSIM7_1626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031477 ops=20306528 p=12 *)
Lemma bsim_1626_00 : halts (TM_from_str "1RB1RE_0LC1LD_0RD1LC_1RA0LE_1LF1LG_1LB1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
