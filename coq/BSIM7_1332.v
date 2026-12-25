(* BSIM7_1332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46385890603459 ops=20930760 p=12 *)
Lemma bsim_1332_00 : halts (TM_from_str "1RB0RF_1RC1RA_1LD1LG_0LF0RE_1LF1LC_1RB0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20930776). vm_cast_no_check (eq_refl (Some true)). Qed.
