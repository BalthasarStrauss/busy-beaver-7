(* BSIM7_10525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925557 ops=44808295 p=12 *)
Lemma bsim_10525_00 : halts (TM_from_str "1RB1LG_1LC0RD_0LD0LB_1RE0LF_1RB0RE_0LA---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44808311). vm_cast_no_check (eq_refl (Some true)). Qed.
