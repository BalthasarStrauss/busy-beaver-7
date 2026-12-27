(* BSIM7_5559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78838911585033 ops=24349864 p=12 *)
Lemma bsim_5559_00 : halts (TM_from_str "1RB0RC_1LC1RG_0RE0LD_1LB1RG_1RA0LF_1LE---_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24349880). vm_cast_no_check (eq_refl (Some true)). Qed.
