(* BSIM7_18165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27456344015282 ops=21309277 p=12 *)
Lemma bsim_18165_00 : halts (TM_from_str "1RB1LF_1RC1LG_0RD0RC_0LE1LB_0LA1LA_1LD0LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309293). vm_cast_no_check (eq_refl (Some true)). Qed.
