(* BSIM7_6985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61314698628 ops=27825377 p=10 *)
Lemma bsim_6985_00 : halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_1LC---_0RF0RE_0LG1LA_1LB1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27825393). vm_cast_no_check (eq_refl (Some true)). Qed.
