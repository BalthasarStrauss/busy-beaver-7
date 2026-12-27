(* BSIM7_8973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153838783674 ops=41257223 p=12 *)
Lemma bsim_8973_00 : halts (TM_from_str "1RB1RF_1RC0RE_1LD1LC_1RA1LE_1LB0LD_1RG0RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41257239). vm_cast_no_check (eq_refl (Some true)). Qed.
