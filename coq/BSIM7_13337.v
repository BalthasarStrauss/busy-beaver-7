(* BSIM7_13337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6252305863502 ops=23919951 p=6 *)
Lemma bsim_13337_00 : halts (TM_from_str "1RB0RG_0LC1RG_1LE1RD_0RC---_1RE0LF_1LB1LG_1RA1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23919967). vm_cast_no_check (eq_refl (Some true)). Qed.
