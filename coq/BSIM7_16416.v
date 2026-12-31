(* BSIM7_16416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127581098005495 ops=21716016 p=12 *)
Lemma bsim_16416_00 : halts (TM_from_str "1RB0RG_1RC0LB_1RD0RF_1LE1RA_---1LF_1LD1LB_0RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21716032). vm_cast_no_check (eq_refl (Some true)). Qed.
