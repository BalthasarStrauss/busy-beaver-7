(* BSIM7_2916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176980618 ops=21075857 p=12 *)
Lemma bsim_2916_00 : halts (TM_from_str "1RB0RD_1LC---_1RC0RD_1LE1RD_0LC1LF_0LD0LG_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075873). vm_cast_no_check (eq_refl (Some true)). Qed.
