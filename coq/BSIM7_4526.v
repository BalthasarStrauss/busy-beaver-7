(* BSIM7_4526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572865085140 ops=21583544 p=12 *)
Lemma bsim_4526_00 : halts (TM_from_str "1RB1LA_1RC0RF_1RD1LE_1LC0LF_1RD0LC_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21583560). vm_cast_no_check (eq_refl (Some true)). Qed.
