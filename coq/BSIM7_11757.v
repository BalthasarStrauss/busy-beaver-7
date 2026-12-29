(* BSIM7_11757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26460861382 ops=28718733 p=9 *)
Lemma bsim_11757_00 : halts (TM_from_str "1RB1LC_0RC0RE_1LD1RE_1LA1RD_---0LF_0RG1LF_0RD1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28718749). vm_cast_no_check (eq_refl (Some true)). Qed.
