(* BSIM7_12136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=84177018521 ops=27241194 p=12 *)
Lemma bsim_12136_00 : ~ halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RA0LG_0LA1LF_1RD1LB_---1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 27241210). vm_cast_no_check (eq_refl (Some false)). Qed.
