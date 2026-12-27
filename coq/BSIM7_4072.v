(* BSIM7_4072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=306633701355 ops=27712747 p=8 *)
Lemma bsim_4072_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA1LF_1RE0RD_1LC1RG_1LG---_0LB0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27712763). vm_cast_no_check (eq_refl (Some true)). Qed.
