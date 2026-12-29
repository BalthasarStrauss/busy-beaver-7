(* BSIM7_2725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16996943948 ops=21202559 p=12 *)
Lemma bsim_2725_00 : halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE1LD_1LA1RE_1LG0RG_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21202575). vm_cast_no_check (eq_refl (Some true)). Qed.
