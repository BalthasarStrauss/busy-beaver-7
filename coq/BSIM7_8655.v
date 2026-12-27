(* BSIM7_8655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132979375728 ops=39492743 p=8 *)
Lemma bsim_8655_00 : halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_1RA0LC_1LD0RA_0LG---_1RA0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39492759). vm_cast_no_check (eq_refl (Some true)). Qed.
