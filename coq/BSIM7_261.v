(* BSIM7_261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146008087228581 ops=90522376 p=12 *)
Lemma bsim_261_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD---_1LE1RF_1LF1LE_1RG0LE_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90522392). vm_cast_no_check (eq_refl (Some true)). Qed.
