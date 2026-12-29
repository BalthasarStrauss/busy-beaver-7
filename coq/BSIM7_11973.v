(* BSIM7_11973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176372818016 ops=25457101 p=12 *)
Lemma bsim_11973_00 : halts (TM_from_str "1RB1LF_1RC1LD_0LB0RE_0LA1LB_1RG1RD_1RG1LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25457117). vm_cast_no_check (eq_refl (Some true)). Qed.
