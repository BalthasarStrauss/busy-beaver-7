(* BSIM7_4215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63946500322 ops=27714032 p=12 *)
Lemma bsim_4215_00 : halts (TM_from_str "1RB1LD_1RC1RA_1LD1RF_1RE0LE_1LA1LF_0LE0RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27714048). vm_cast_no_check (eq_refl (Some true)). Qed.
