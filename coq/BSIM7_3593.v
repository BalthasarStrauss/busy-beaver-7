(* BSIM7_3593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69236070881025 ops=37972867 p=12 *)
Lemma bsim_3593_00 : halts (TM_from_str "1RB0LE_1RC---_0RD1RF_1LE0RG_0LA1LE_1RG0RA_0RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37972883). vm_cast_no_check (eq_refl (Some true)). Qed.
