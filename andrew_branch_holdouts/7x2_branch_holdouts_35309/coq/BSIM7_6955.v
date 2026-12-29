(* BSIM7_6955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1559445548620 ops=230599593 p=6 *)
Lemma bsim_6955_00 : halts (TM_from_str "1RB0LF_0LC---_1RE1LD_1LC0LA_0LF0RE_0RC1LG_0LD1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 230599609). vm_cast_no_check (eq_refl (Some true)). Qed.
