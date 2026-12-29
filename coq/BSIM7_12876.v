(* BSIM7_12876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66275674772 ops=33414495 p=12 *)
Lemma bsim_12876_00 : halts (TM_from_str "1RB0LF_1LC0LD_0RD0LB_---1LE_1LF0RA_0RG1LE_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33414511). vm_cast_no_check (eq_refl (Some true)). Qed.
