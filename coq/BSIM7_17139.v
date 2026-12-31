(* BSIM7_17139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002165199824 ops=22886031 p=12 *)
Lemma bsim_17139_00 : halts (TM_from_str "1RB---_0RC0RF_1LD1RB_0LE1LG_1RA0LC_0RA0RF_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22886047). vm_cast_no_check (eq_refl (Some true)). Qed.
