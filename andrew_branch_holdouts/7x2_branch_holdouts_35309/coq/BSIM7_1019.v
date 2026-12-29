(* BSIM7_1019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148643203853 ops=2092311 p=12 *)
Lemma bsim_1019_00 : halts (TM_from_str "1RB---_1LC1LA_1LD1LB_1LE0RE_1RF0LC_0RF0RG_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2092327). vm_cast_no_check (eq_refl (Some true)). Qed.
