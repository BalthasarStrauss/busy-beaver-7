(* BSIM7_15202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25975849578621 ops=20872420 p=12 *)
Lemma bsim_15202_00 : halts (TM_from_str "1RB0LA_1LC---_0RD1RC_1LE1RF_1LF1LE_0RA0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20872436). vm_cast_no_check (eq_refl (Some true)). Qed.
