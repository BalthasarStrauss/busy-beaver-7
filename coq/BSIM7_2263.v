(* BSIM7_2263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73806689942 ops=31667277 p=12 *)
Lemma bsim_2263_00 : halts (TM_from_str "1RB0LE_0RC0LC_1LD0RF_0LA0LE_1LB0LB_1RG---_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31667293). vm_cast_no_check (eq_refl (Some true)). Qed.
