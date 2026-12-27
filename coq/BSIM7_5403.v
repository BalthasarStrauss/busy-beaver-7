(* BSIM7_5403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63946500328 ops=27714032 p=12 *)
Lemma bsim_5403_00 : halts (TM_from_str "1RB1LD_1RC1RA_1LB1RF_1RE0LE_1LA1LF_0LE0RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27714048). vm_cast_no_check (eq_refl (Some true)). Qed.
