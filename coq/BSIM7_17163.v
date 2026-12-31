(* BSIM7_17163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1298782640642 ops=23868626 p=12 *)
Lemma bsim_17163_00 : halts (TM_from_str "1RB1LF_0RC---_0RD0RG_1LE0RF_1RA1LC_1RC0LG_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23868642). vm_cast_no_check (eq_refl (Some true)). Qed.
