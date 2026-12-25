(* BSIM7_1051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199308986777986 ops=86568754 p=12 *)
Lemma bsim_1051_00 : halts (TM_from_str "1RB0LG_1RC0RB_0LD1RB_1LF1LE_0LD1LE_0LA0RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86568770). vm_cast_no_check (eq_refl (Some true)). Qed.
