(* BSIM7_6852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71712926038726 ops=27553267 p=8 *)
Lemma bsim_6852_00 : halts (TM_from_str "1RB1RG_1RC1RD_1RD1RG_1LE0LF_---0LD_1RA0LB_0RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27553283). vm_cast_no_check (eq_refl (Some true)). Qed.
