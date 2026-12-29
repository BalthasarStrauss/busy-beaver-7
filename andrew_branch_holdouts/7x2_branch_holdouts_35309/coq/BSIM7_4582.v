(* BSIM7_4582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046254 ops=54157941 p=12 *)
Lemma bsim_4582_00 : halts (TM_from_str "1RB0LE_1LC---_1LA1RD_1LB0RE_1RF1LE_1RC0RG_0LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54157957). vm_cast_no_check (eq_refl (Some true)). Qed.
