(* BSIM7_2139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11125217291 ops=9291715 p=12 *)
Lemma bsim_2139_00 : halts (TM_from_str "1RB---_1RC0LE_1LD1RB_1RE1LD_1LF1LB_1RG0LA_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9291731). vm_cast_no_check (eq_refl (Some true)). Qed.
