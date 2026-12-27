(* BSIM7_6615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81038920798143 ops=36067116 p=12 *)
Lemma bsim_6615_00 : halts (TM_from_str "1RB1RE_1LC0LG_1RE1LD_0LC1LF_1RA0RA_---1LB_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36067132). vm_cast_no_check (eq_refl (Some true)). Qed.
