(* BSIM7_11729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39901637278 ops=23967555 p=12 *)
Lemma bsim_11729_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LD1LF_1RE1LF_0RG1LA_0RB1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23967571). vm_cast_no_check (eq_refl (Some true)). Qed.
