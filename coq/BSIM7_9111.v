(* BSIM7_9111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63926501123894 ops=25822016 p=12 *)
Lemma bsim_9111_00 : halts (TM_from_str "1RB1RB_1RC0RG_1LD1RC_1RF0LE_1LD1LC_---0RA_0RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25822032). vm_cast_no_check (eq_refl (Some true)). Qed.
