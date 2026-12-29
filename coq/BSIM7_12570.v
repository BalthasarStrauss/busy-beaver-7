(* BSIM7_12570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=433801224116 ops=39956654 p=8 *)
Lemma bsim_12570_00 : halts (TM_from_str "1RB0LF_1RC1RB_1RD0RB_1LE1RG_1RF0LE_1LA0LC_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39956670). vm_cast_no_check (eq_refl (Some true)). Qed.
