(* BSIM7_1755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857356606761 ops=4659635 p=12 *)
Lemma bsim_1755_00 : halts (TM_from_str "1RB1RG_1RC1RB_1LD---_1LE1LD_1LF1LE_1RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4659651). vm_cast_no_check (eq_refl (Some true)). Qed.
