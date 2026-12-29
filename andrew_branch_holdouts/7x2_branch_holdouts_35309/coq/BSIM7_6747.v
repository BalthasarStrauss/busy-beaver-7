(* BSIM7_6747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4994533103319492 ops=193040422 p=12 *)
Lemma bsim_6747_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1RA1LB_0LG0RD_0RG1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 193040438). vm_cast_no_check (eq_refl (Some true)). Qed.
