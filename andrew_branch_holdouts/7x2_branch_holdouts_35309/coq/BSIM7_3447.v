(* BSIM7_3447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583214394098 ops=30682374 p=12 *)
Lemma bsim_3447_00 : halts (TM_from_str "1RB0LA_1RC0RE_0LD0LF_1RF0LE_---1RF_1LA0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
