(* BSIM7_10821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91629021014772 ops=45437489 p=12 *)
Lemma bsim_10821_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_0LE0RB_1LA1LA_1RE0RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45437505). vm_cast_no_check (eq_refl (Some true)). Qed.
