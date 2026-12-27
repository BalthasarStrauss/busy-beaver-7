(* BSIM7_9905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44207905694467 ops=43306459 p=8 *)
Lemma bsim_9905_00 : halts (TM_from_str "1RB---_1RC0RD_0LD0RA_1LG1LE_0LF0RF_0LD1LF_1RG0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43306475). vm_cast_no_check (eq_refl (Some true)). Qed.
