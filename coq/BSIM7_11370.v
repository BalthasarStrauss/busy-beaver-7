(* BSIM7_11370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117941191004643 ops=47060069 p=6 *)
Lemma bsim_11370_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD0RF_0LA0LE_0LC1LE_1LD0RG_---0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47060085). vm_cast_no_check (eq_refl (Some true)). Qed.
