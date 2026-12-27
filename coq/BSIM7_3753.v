(* BSIM7_3753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41814319184460 ops=31488965 p=12 *)
Lemma bsim_3753_00 : halts (TM_from_str "1RB0LA_0LC1LB_1RD1LA_0RE0RD_0LA1RF_0RG0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31488981). vm_cast_no_check (eq_refl (Some true)). Qed.
