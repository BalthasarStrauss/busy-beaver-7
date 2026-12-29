(* BSIM7_14727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29406003863 ops=25772490 p=8 *)
Lemma bsim_14727_00 : halts (TM_from_str "1RB---_0RC0RG_1LD0LF_0LE0LB_0LF0LC_0RA0LB_0RB1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25772506). vm_cast_no_check (eq_refl (Some true)). Qed.
