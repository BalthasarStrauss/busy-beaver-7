(* BSIM7_5934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35130640607354 ops=23205620 p=12 *)
Lemma bsim_5934_00 : halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_1LB0LF_1RC1RG_1LD0RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23205636). vm_cast_no_check (eq_refl (Some true)). Qed.
