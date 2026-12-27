(* BSIM7_7363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186785360 ops=21075843 p=12 *)
Lemma bsim_7363_00 : halts (TM_from_str "1RB0LC_1LC1LF_0LD1LB_1RD0RE_1LC1RE_1LG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
