(* BSIM7_9959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237806830327230 ops=43507831 p=12 *)
Lemma bsim_9959_00 : halts (TM_from_str "1RB1RA_1LB0RC_1RF1RD_1LE1RG_0LC0LE_1LA1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43507847). vm_cast_no_check (eq_refl (Some true)). Qed.
