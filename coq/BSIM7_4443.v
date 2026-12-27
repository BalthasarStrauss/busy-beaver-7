(* BSIM7_4443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41947482789637 ops=26510248 p=12 *)
Lemma bsim_4443_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RA1RE_1RC0RF_1RE1RG_0LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26510264). vm_cast_no_check (eq_refl (Some true)). Qed.
