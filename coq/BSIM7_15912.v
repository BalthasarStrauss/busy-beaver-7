(* BSIM7_15912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24412048212 ops=27679450 p=10 *)
Lemma bsim_15912_00 : halts (TM_from_str "1RB0RD_1LC---_1LD0RC_0RE0LG_0RF1RD_1LF1RA_0RB0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27679466). vm_cast_no_check (eq_refl (Some true)). Qed.
