(* BSIM7_16983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40968719709 ops=21184087 p=12 *)
Lemma bsim_16983_00 : halts (TM_from_str "1RB0LC_1RC0RE_0LD1RB_1LA1LE_0LG1RF_---0RG_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21184103). vm_cast_no_check (eq_refl (Some true)). Qed.
