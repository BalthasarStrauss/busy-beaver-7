(* BSIM7_3726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63536076754 ops=28291059 p=12 *)
Lemma bsim_3726_00 : halts (TM_from_str "1RB1RD_0LC1RG_0LD1LB_0LE0RA_1LF1RE_1RG1LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28291075). vm_cast_no_check (eq_refl (Some true)). Qed.
