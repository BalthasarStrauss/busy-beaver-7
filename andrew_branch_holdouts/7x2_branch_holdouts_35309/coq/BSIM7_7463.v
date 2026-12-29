(* BSIM7_7463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26085521397 ops=350268835 p=11 *)
Lemma bsim_7463_00 : halts (TM_from_str "1RB0RF_1RC---_1RD0RF_1LE0RG_0RF0LE_1LG1RA_0LA0LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 350268851). vm_cast_no_check (eq_refl (Some true)). Qed.
