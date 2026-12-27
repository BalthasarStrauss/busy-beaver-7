(* BSIM7_8370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169667415152 ops=39358659 p=12 *)
Lemma bsim_8370_00 : halts (TM_from_str "1RB0RD_0LC0RE_1LG1LD_1LE1LB_1RF1LG_---1RA_0LD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39358675). vm_cast_no_check (eq_refl (Some true)). Qed.
