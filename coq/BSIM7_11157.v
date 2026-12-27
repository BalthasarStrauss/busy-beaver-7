(* BSIM7_11157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=167770720966235 ops=43651669 p=12 *)
Lemma bsim_11157_00 : halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0RE1LF_1LG0RD_0RG1LA_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43651685). vm_cast_no_check (eq_refl (Some true)). Qed.
