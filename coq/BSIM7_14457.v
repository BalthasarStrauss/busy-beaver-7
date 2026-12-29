(* BSIM7_14457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29751883201601 ops=23993540 p=12 *)
Lemma bsim_14457_00 : halts (TM_from_str "1RB---_1RC1RF_1RD0RA_1RE1RB_1RF1LG_1LE1RD_1LE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23993556). vm_cast_no_check (eq_refl (Some true)). Qed.
