(* BSIM7_2535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30780163069644 ops=21266923 p=12 *)
Lemma bsim_2535_00 : halts (TM_from_str "1RB---_0RC0RE_1LD1RG_0LE0RF_1RA0LF_0LB0LF_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21266939). vm_cast_no_check (eq_refl (Some true)). Qed.
