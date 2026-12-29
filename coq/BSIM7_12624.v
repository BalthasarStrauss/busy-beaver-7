(* BSIM7_12624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186785360 ops=21075843 p=12 *)
Lemma bsim_12624_00 : halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_1LC1LF_1RE0RB_1LG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
