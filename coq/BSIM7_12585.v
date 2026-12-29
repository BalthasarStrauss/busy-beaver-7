(* BSIM7_12585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=600646524501583 ops=40740991 p=12 *)
Lemma bsim_12585_00 : halts (TM_from_str "1RB0LE_1RC0LF_1RD1LD_1LA1RG_---1LC_1LC1LF_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40741007). vm_cast_no_check (eq_refl (Some true)). Qed.
