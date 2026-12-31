(* BSIM7_16957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154401537640486 ops=23442532 p=8 *)
Lemma bsim_16957_00 : halts (TM_from_str "1RB1RF_0RC0LF_1LD1RG_0LE0RF_1LF0RC_1RA0LD_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23442548). vm_cast_no_check (eq_refl (Some true)). Qed.
