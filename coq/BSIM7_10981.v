(* BSIM7_10981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=307603136484 ops=46433644 p=8 *)
Lemma bsim_10981_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LD1LE_1RA0LC_1LD1LF_0RD1LG_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46433660). vm_cast_no_check (eq_refl (Some true)). Qed.
