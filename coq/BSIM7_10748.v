(* BSIM7_10748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104274844501108 ops=45054540 p=12 *)
Lemma bsim_10748_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LG_0RA---_0LF0LG_1LA0RC_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.
