(* BSIM7_1985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1099880889 ops=8047383 p=12 *)
Lemma bsim_1985_00 : ~ halts (TM_from_str "1RB0LB_0LC1LE_1RC1LD_0LB0LA_0LF0RG_1RA1LG_---1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8047399). vm_cast_no_check (eq_refl (Some false)). Qed.
