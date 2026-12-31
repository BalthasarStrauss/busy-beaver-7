(* BSIM7_18681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34958740241256 ops=23411686 p=12 *)
Lemma bsim_18681_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1LE1RG_1RB1LF_0LE0LF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23411702). vm_cast_no_check (eq_refl (Some true)). Qed.
