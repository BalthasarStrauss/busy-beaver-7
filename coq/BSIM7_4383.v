(* BSIM7_4383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73014822793705 ops=35772571 p=9 *)
Lemma bsim_4383_00 : halts (TM_from_str "1RB0RF_0LC0LE_0RE1LD_1LB0LB_1RA0RG_0LG1RE_0RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35772587). vm_cast_no_check (eq_refl (Some true)). Qed.
