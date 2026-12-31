(* BSIM7_17972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23799210596344 ops=20522109 p=10 *)
Lemma bsim_17972_00 : halts (TM_from_str "1RB0LE_0RC1RB_1RD0RE_1LA1RG_0RF0LE_1LD---_1RD0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20522125). vm_cast_no_check (eq_refl (Some true)). Qed.
