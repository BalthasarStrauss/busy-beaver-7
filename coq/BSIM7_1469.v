(* BSIM7_1469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51121589268193 ops=23846530 p=12 *)
Lemma bsim_1469_00 : halts (TM_from_str "1RB0LE_0LC0RC_0RE1LD_1RB0LD_1LF1RG_0LA---_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23846546). vm_cast_no_check (eq_refl (Some true)). Qed.
