(* BSIM7_2036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=243652459241 ops=29223461 p=10 *)
Lemma bsim_2036_00 : halts (TM_from_str "1RB0LE_0RC1RD_1LA0RA_1RC---_0LG0LF_1RG1LF_1RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29223477). vm_cast_no_check (eq_refl (Some true)). Qed.
