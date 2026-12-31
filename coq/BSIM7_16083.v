(* BSIM7_16083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=59407737765 ops=20045182 p=12 *)
Lemma bsim_16083_00 : ~ halts (TM_from_str "1RB0LG_1LC1RD_1RD1LA_1RA1LE_0LD1RF_0RC0LE_---0LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
