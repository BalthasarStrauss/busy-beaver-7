(* BSIM7_6899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18217672359 ops=33673904 p=12 *)
Lemma bsim_6899_00 : halts (TM_from_str "1RB0RE_1RC0RD_1LB---_1LF0LE_0RF0LD_1RG0LF_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33673920). vm_cast_no_check (eq_refl (Some true)). Qed.
