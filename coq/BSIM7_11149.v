(* BSIM7_11149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320094697507777 ops=41391074 p=12 *)
Lemma bsim_11149_00 : halts (TM_from_str "1RB0LC_0RC1RD_1LA1RF_1RE0LD_1RC0RF_1LG0RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41391090). vm_cast_no_check (eq_refl (Some true)). Qed.
