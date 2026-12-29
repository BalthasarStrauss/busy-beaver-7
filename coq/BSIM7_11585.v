(* BSIM7_11585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24833096717 ops=33612760 p=6 *)
Lemma bsim_11585_00 : halts (TM_from_str "1RB---_1LC0LC_1RE0LD_1LC1LB_1RE0LF_1RD1RG_0RF0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33612776). vm_cast_no_check (eq_refl (Some true)). Qed.
