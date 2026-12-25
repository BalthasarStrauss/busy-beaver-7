(* BSIM7_1468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9437512134156 ops=23818619 p=12 *)
Lemma bsim_1468_00 : halts (TM_from_str "1RB0LA_0LC0RE_0LA1LD_1RB1LA_1RF1LA_1RC1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23818635). vm_cast_no_check (eq_refl (Some true)). Qed.
