(* BSIM7_6559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4366138883 ops=177029615 p=6 *)
Lemma bsim_6559_00 : ~ halts (TM_from_str "1RB0LC_1LC0RB_1LE1LD_1LA0RD_0LF1LG_1RD1LF_---1RE") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 177029631). vm_cast_no_check (eq_refl (Some false)). Qed.
