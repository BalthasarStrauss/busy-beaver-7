(* BSIM7_3528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16105852865753 ops=28343139 p=10 *)
Lemma bsim_3528_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LA0RA_1RE1LC_1RC1RF_---1RG_1RD1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28343155). vm_cast_no_check (eq_refl (Some true)). Qed.
