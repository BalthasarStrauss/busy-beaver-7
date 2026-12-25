(* BSIM7_1254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20524717470488 ops=22563193 p=12 *)
Lemma bsim_1254_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RC_1LE1RB_0LA0LE_1RG---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22563209). vm_cast_no_check (eq_refl (Some true)). Qed.
