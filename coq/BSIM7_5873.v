(* BSIM7_5873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170467441905320 ops=36728933 p=12 *)
Lemma bsim_5873_00 : halts (TM_from_str "1RB---_1RC0RF_1RD1RB_0LE1LD_1LB1LD_0RA0RG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36728949). vm_cast_no_check (eq_refl (Some true)). Qed.
