(* BSIM7_2750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101720512416445 ops=30424448 p=12 *)
Lemma bsim_2750_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LD1RD_0LA0RE_1RF0LB_0RB0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30424464). vm_cast_no_check (eq_refl (Some true)). Qed.
