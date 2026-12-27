(* BSIM7_6646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368903562917 ops=20466202 p=11 *)
Lemma bsim_6646_00 : halts (TM_from_str "1RB0RG_1RC0RD_1RD---_0LE1RF_0LB1LE_0RG1LB_1RA1RG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20466218). vm_cast_no_check (eq_refl (Some true)). Qed.
