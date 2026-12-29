(* BSIM7_3987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65422658419 ops=37435217 p=10 *)
Lemma bsim_3987_00 : halts (TM_from_str "1RB0RB_1RC1RB_1LD1LG_1RF0LE_0LD0LC_---0RA_1LA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37435233). vm_cast_no_check (eq_refl (Some true)). Qed.
