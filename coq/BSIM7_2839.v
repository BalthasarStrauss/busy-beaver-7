(* BSIM7_2839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53177265018719 ops=35656049 p=9 *)
Lemma bsim_2839_00 : halts (TM_from_str "1RB1RD_1LB0LC_1RD0LF_0RE1LG_0RB0RC_0LA1LA_---1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35656065). vm_cast_no_check (eq_refl (Some true)). Qed.
