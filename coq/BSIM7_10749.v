(* BSIM7_10749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104274811874904 ops=45054540 p=12 *)
Lemma bsim_10749_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LF_0LE---_1LA0RC_1RB1LC_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.
