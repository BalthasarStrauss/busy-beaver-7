(* BSIM7_1492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89247502493 ops=2754552 p=6 *)
Lemma bsim_1492_00 : halts (TM_from_str "1RB0LG_0RC0LF_1RD1RA_0RE1LD_1RF0RD_1LB0LF_------") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 2754568). vm_cast_no_check (eq_refl (Some true)). Qed.
