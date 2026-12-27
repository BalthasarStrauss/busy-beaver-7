(* BSIM7_5288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42734382693451 ops=33017444 p=12 *)
Lemma bsim_5288_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_---1RE_0RB0RE_1LC0RG_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33017460). vm_cast_no_check (eq_refl (Some true)). Qed.
