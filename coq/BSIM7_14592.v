(* BSIM7_14592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64970882392 ops=23148444 p=9 *)
Lemma bsim_14592_00 : halts (TM_from_str "1RB0LA_1RC1LG_0RD1RA_1LE1RF_1LA1RG_---1RD_1RE0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23148460). vm_cast_no_check (eq_refl (Some true)). Qed.
