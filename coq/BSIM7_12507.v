(* BSIM7_12507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241511863802 ops=29963298 p=8 *)
Lemma bsim_12507_00 : halts (TM_from_str "1RB0RF_1RC---_1LD1LE_1RC0LC_0LD1RA_1RG1RB_0LG0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963314). vm_cast_no_check (eq_refl (Some true)). Qed.
