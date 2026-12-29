(* BSIM7_14445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10108695497371 ops=23108164 p=10 *)
Lemma bsim_14445_00 : halts (TM_from_str "1RB0RF_1RC1LE_1LD---_0LE0LB_1LF1RG_1RA0LG_0RD0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23108180). vm_cast_no_check (eq_refl (Some true)). Qed.
