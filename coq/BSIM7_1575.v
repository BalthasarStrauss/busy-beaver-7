(* BSIM7_1575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79367074835122 ops=24680540 p=12 *)
Lemma bsim_1575_00 : halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1RA0LE_0LC1LD_0RG---_0LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24680556). vm_cast_no_check (eq_refl (Some true)). Qed.
