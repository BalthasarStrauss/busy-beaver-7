(* BSIM7_3580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=88810332134 ops=35783990 p=10 *)
Lemma bsim_3580_00 : ~ halts (TM_from_str "1RB1LE_0RC0RC_1RD1RE_1LA1RF_1LA1LF_0LA0RG_---1RC") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 35784006). vm_cast_no_check (eq_refl (Some false)). Qed.
