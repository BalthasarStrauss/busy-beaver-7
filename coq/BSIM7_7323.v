(* BSIM7_7323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52465751995268 ops=20229444 p=10 *)
Lemma bsim_7323_00 : halts (TM_from_str "1RB0RF_1LC---_1LD0LC_1LE0LA_0RF0LB_1LB1RG_0RA0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20229460). vm_cast_no_check (eq_refl (Some true)). Qed.
