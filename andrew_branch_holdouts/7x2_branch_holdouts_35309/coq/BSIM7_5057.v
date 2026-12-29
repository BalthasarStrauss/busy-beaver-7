(* BSIM7_5057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=461577779051157 ops=70668036 p=12 *)
Lemma bsim_5057_00 : halts (TM_from_str "1RB1LD_1LC0RG_0LB1RA_---0LE_1RF0LE_0RC0RD_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
