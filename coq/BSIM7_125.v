(* BSIM7_125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2611882086947 ops=98099552 p=8 *)
Lemma bsim_125_00 : halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LE1LD_1RF0LE_0RG1RA_0LC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 98099568). vm_cast_no_check (eq_refl (Some true)). Qed.
