(* BSIM7_3370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112586207138617 ops=38585482 p=12 *)
Lemma bsim_3370_00 : halts (TM_from_str "1RB1RA_1LC0RF_1LE1RD_1RA0RB_1RF0LB_1RG1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38585498). vm_cast_no_check (eq_refl (Some true)). Qed.
