(* BSIM7_10772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124058437593305 ops=45212145 p=8 *)
Lemma bsim_10772_00 : halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_0LA0RB_1LC1RF_0LB0RG_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45212161). vm_cast_no_check (eq_refl (Some true)). Qed.
