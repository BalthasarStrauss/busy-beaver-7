(* BSIM7_6563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15481491726333 ops=30667476 p=8 *)
Lemma bsim_6563_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_0RE1RA_1LC1RF_0RG0RD_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30667492). vm_cast_no_check (eq_refl (Some true)). Qed.
