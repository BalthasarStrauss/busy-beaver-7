(* BSIM7_3992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196939183060773 ops=37460253 p=12 *)
Lemma bsim_3992_00 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA0RF_0LA0RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37460269). vm_cast_no_check (eq_refl (Some true)). Qed.
