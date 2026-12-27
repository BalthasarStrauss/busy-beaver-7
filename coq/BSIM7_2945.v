(* BSIM7_2945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973660439620 ops=23058670 p=8 *)
Lemma bsim_2945_00 : halts (TM_from_str "1RB0RE_1LC1RG_0RE0LD_0LC1LD_1LF1RA_1RE---_1LG1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.
