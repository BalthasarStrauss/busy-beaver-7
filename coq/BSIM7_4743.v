(* BSIM7_4743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78005802968 ops=35151915 p=10 *)
Lemma bsim_4743_00 : halts (TM_from_str "1RB1RC_0RC0RF_1LD0LE_1RA1LC_---1LA_1RG1RD_1RF0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35151931). vm_cast_no_check (eq_refl (Some true)). Qed.
