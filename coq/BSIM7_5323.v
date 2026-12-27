(* BSIM7_5323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186072543187927 ops=34318568 p=12 *)
Lemma bsim_5323_00 : halts (TM_from_str "1RB0LF_1LC0RG_1LF0LD_0LE---_0RB1LE_1LA0LA_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34318584). vm_cast_no_check (eq_refl (Some true)). Qed.
