(* BSIM7_6745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58378416391147 ops=31326498 p=7 *)
Lemma bsim_6745_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RC1RE_1RF0RB_1RD0RG_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31326514). vm_cast_no_check (eq_refl (Some true)). Qed.
