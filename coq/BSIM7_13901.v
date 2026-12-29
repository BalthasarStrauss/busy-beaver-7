(* BSIM7_13901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101693774625 ops=22908083 p=12 *)
Lemma bsim_13901_00 : halts (TM_from_str "1RB1RG_0LC0RC_0LE1RD_0LE---_1LG0RF_1RE1LG_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22908099). vm_cast_no_check (eq_refl (Some true)). Qed.
