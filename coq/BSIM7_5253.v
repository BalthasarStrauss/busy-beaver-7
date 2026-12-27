(* BSIM7_5253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431589078053 ops=28246190 p=12 *)
Lemma bsim_5253_00 : halts (TM_from_str "1RB1RF_1LC0LE_1RC1LD_1RB1LF_---1LB_1LG0RF_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28246206). vm_cast_no_check (eq_refl (Some true)). Qed.
