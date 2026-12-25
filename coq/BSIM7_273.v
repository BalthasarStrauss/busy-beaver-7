(* BSIM7_273.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=658458296933960 ops=57270385 p=12 *)
Lemma bsim_273_00 : halts (TM_from_str "1RB1LA_1LC0RB_1LE1LD_1RB---_1LF1LE_0LG1LA_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57270401). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=630393905411578 ops=73054196 p=12 *)
Lemma bsim_273_01 : halts (TM_from_str "1RB0LE_1RC1LG_1RD0RC_1LA1RC_1LF1RD_0LB1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73054212). vm_cast_no_check (eq_refl (Some true)). Qed.
