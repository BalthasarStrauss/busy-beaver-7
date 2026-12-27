(* BSIM7_5886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36245317264930 ops=36865690 p=12 *)
Lemma bsim_5886_00 : halts (TM_from_str "1RB0RC_0LC0RE_1RD1LC_0RG1RE_1RA0RF_1RB1LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.
