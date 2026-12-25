(* BSIM7_1098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921227727 ops=21211496 p=12 *)
Lemma bsim_1098_00 : halts (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LG_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211512). vm_cast_no_check (eq_refl (Some true)). Qed.
