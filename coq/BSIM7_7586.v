(* BSIM7_7586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36334929644892 ops=25148860 p=10 *)
Lemma bsim_7586_00 : halts (TM_from_str "1RB0RG_1RC1RF_0RD1LE_0LE1RA_1LC0LE_---1RE_0RD1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25148876). vm_cast_no_check (eq_refl (Some true)). Qed.
