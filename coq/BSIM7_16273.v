(* BSIM7_16273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32209937422 ops=20310110 p=12 *)
Lemma bsim_16273_00 : ~ halts (TM_from_str "1RB0LE_0RC0RF_1LD1RB_1LA1LG_0LC1LE_0RA1RF_0RB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20310126). vm_cast_no_check (eq_refl (Some false)). Qed.
