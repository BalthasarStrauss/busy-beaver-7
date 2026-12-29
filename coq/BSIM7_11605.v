(* BSIM7_11605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63661337513184 ops=36917177 p=10 *)
Lemma bsim_11605_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_0RB1RF_0RC0RG_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36917193). vm_cast_no_check (eq_refl (Some true)). Qed.
