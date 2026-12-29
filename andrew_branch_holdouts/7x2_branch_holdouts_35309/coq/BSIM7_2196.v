(* BSIM7_2196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4538921208 ops=10428813 p=4 *)
Lemma bsim_2196_00 : ~ halts (TM_from_str "1RB1LA_0RC1LE_0RD1RF_1RE0LB_0LA1RD_0RA1RG_---1LF") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 10428829). vm_cast_no_check (eq_refl (Some false)). Qed.
