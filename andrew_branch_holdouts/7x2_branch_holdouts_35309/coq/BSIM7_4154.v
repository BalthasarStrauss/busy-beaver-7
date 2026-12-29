(* BSIM7_4154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104127398891663 ops=45643716 p=12 *)
Lemma bsim_4154_00 : halts (TM_from_str "1RB1LF_1RC1RG_0LD1LC_1RG1LE_1RC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45643732). vm_cast_no_check (eq_refl (Some true)). Qed.
