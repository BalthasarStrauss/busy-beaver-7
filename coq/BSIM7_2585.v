(* BSIM7_2585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195185378 ops=27247287 p=12 *)
Lemma bsim_2585_00 : halts (TM_from_str "1RB1LC_1LA0RA_0RD1RF_1LD0LE_1RF0LF_1RC0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247303). vm_cast_no_check (eq_refl (Some true)). Qed.
