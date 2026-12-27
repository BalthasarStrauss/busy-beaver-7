(* BSIM7_3165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47916708958363 ops=20122919 p=12 *)
Lemma bsim_3165_00 : halts (TM_from_str "1RB---_0LB1RC_0RD1RG_1LE0RG_0RF0LE_1LD1RF_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.
