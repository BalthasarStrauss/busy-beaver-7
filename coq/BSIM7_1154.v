(* BSIM7_1154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790654006593 ops=22525587 p=12 *)
Lemma bsim_1154_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LD0RB_1LE1LD_0LF1LA_0RA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525603). vm_cast_no_check (eq_refl (Some true)). Qed.
