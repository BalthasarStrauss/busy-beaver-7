(* BSIM7_14210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96255850711 ops=24590490 p=12 *)
Lemma bsim_14210_00 : halts (TM_from_str "1RB1LA_1RC1RG_1LC0RD_0RF0LE_1LD1RE_---1RA_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24590506). vm_cast_no_check (eq_refl (Some true)). Qed.
