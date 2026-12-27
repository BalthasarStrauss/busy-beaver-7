(* BSIM7_4599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583101746719 ops=31111467 p=12 *)
Lemma bsim_4599_00 : halts (TM_from_str "1RB0RD_1RC1LE_1LA0LF_1RG1LC_---1RC_0LB1LD_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111483). vm_cast_no_check (eq_refl (Some true)). Qed.
