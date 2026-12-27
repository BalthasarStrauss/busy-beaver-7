(* BSIM7_2254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639828119369 ops=31518093 p=7 *)
Lemma bsim_2254_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_0LF1LE_0RF---_0RG1LC_1LF0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
