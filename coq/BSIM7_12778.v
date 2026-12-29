(* BSIM7_12778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14249096138948 ops=21612804 p=12 *)
Lemma bsim_12778_00 : halts (TM_from_str "1RB1LC_0LC---_0RE1LD_1LE0LC_1RF0LA_1RA1RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21612820). vm_cast_no_check (eq_refl (Some true)). Qed.
