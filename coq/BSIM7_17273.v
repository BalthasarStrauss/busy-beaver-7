(* BSIM7_17273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68976970836448 ops=24202073 p=12 *)
Lemma bsim_17273_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LA1LD_1LE---_0LB0LG_0RA1RF_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24202089). vm_cast_no_check (eq_refl (Some true)). Qed.
