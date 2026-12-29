(* BSIM7_7897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172259420047233 ops=777294499 p=12 *)
Lemma bsim_7897_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_1RE1RG_0RC0RE_1LB0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 777294515). vm_cast_no_check (eq_refl (Some true)). Qed.
