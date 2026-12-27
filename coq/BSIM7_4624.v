(* BSIM7_4624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=29737498481 ops=20045182 p=12 *)
Lemma bsim_4624_00 : ~ halts (TM_from_str "1RB0LG_1LC1RD_1RF1LA_1RA1LE_0LD1RF_1RA0RC_---0LD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
