(* BSIM7_9862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78191162716741 ops=43156854 p=12 *)
Lemma bsim_9862_00 : halts (TM_from_str "1RB0LF_1LC0RC_1RA0LD_1LE1LG_1LA0LE_---1LA_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43156870). vm_cast_no_check (eq_refl (Some true)). Qed.
