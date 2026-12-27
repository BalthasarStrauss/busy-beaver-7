(* BSIM7_2244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53613699194637 ops=31460540 p=8 *)
Lemma bsim_2244_00 : halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_0RE0LC_0RF0RG_1RA1LG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31460556). vm_cast_no_check (eq_refl (Some true)). Qed.
