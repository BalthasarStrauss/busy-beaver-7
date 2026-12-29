(* BSIM7_048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 48) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12781783253 ops=177377171 p=12 *)
Lemma bsim_048_00 : halts (TM_from_str "1RB---_1LC1LA_1RF0LD_1RE0LB_1LF0RE_1LG0RD_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 177377187). vm_cast_no_check (eq_refl (Some true)). Qed.
