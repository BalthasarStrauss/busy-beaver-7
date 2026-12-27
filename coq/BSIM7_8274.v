(* BSIM7_8274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90886710057287 ops=38853412 p=9 *)
Lemma bsim_8274_00 : halts (TM_from_str "1RB0RF_1RC1RB_1LD1RD_1RA0LE_1LF1LD_1RG1LD_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38853428). vm_cast_no_check (eq_refl (Some true)). Qed.
