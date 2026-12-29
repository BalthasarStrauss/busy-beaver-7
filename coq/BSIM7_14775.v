(* BSIM7_14775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696730611356 ops=23060615 p=12 *)
Lemma bsim_14775_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF1LE_0LC0LA_1RG0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.
