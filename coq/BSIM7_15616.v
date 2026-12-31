(* BSIM7_15616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58913391236 ops=26820067 p=12 *)
Lemma bsim_15616_00 : halts (TM_from_str "1RB1RA_1LC1RE_1LD1LB_1RA0RC_1LF0RB_---1LG_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26820083). vm_cast_no_check (eq_refl (Some true)). Qed.
