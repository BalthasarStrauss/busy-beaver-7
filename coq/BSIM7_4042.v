(* BSIM7_4042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468412271477 ops=23632250 p=12 *)
Lemma bsim_4042_00 : halts (TM_from_str "1RB0LG_1LC0RD_0RD1LA_1RD0RE_0RF1RA_1RA---_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23632266). vm_cast_no_check (eq_refl (Some true)). Qed.
