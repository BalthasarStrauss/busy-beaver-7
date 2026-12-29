(* BSIM7_14940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15590883754809 ops=21626023 p=12 *)
Lemma bsim_14940_00 : halts (TM_from_str "1RB0RC_0RC1LE_1RD0LA_1LE0RF_1LB0LE_0RD1RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21626039). vm_cast_no_check (eq_refl (Some true)). Qed.
