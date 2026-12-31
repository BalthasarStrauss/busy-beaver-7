(* BSIM7_15924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31926707203131 ops=27727843 p=12 *)
Lemma bsim_15924_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_0RA0RE_1LA1LE_1LC0RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27727859). vm_cast_no_check (eq_refl (Some true)). Qed.
