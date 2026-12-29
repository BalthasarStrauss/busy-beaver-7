(* BSIM7_13789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45967926486 ops=21321896 p=10 *)
Lemma bsim_13789_00 : halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1RC1LE_1RB0LD_0LG1LB_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21321912). vm_cast_no_check (eq_refl (Some true)). Qed.
