(* BSIM7_1338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2587726844310 ops=21546094 p=12 *)
Lemma bsim_1338_00 : halts (TM_from_str "1RB---_0LC0RG_1LD0RC_0LE1LA_0RF1LB_0LG1RE_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21546110). vm_cast_no_check (eq_refl (Some true)). Qed.
