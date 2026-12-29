(* BSIM7_6846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15680635172 ops=220251269 p=12 *)
Lemma bsim_6846_00 : halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1LF1RE_1RG1RB_1LG---_1LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 220251285). vm_cast_no_check (eq_refl (Some true)). Qed.
