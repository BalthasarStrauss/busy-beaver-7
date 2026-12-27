(* BSIM7_10883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89507265245384 ops=45873822 p=10 *)
Lemma bsim_10883_00 : halts (TM_from_str "1RB0LC_0LC1LE_1LA1RD_0RC1RD_1LG1LF_1RC0LB_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45873838). vm_cast_no_check (eq_refl (Some true)). Qed.
