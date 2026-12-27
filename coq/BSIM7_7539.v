(* BSIM7_7539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17792955967683 ops=23986093 p=12 *)
Lemma bsim_7539_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD1RA_0RE1RG_1RF0RB_1LA0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23986109). vm_cast_no_check (eq_refl (Some true)). Qed.
