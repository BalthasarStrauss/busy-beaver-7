(* BSIM7_6698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69115284308716 ops=25234128 p=7 *)
Lemma bsim_6698_00 : halts (TM_from_str "1RB0LC_1RC1RD_1LD1LG_0RF0LE_1LA1RE_---1RA_0LC0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25234144). vm_cast_no_check (eq_refl (Some true)). Qed.
