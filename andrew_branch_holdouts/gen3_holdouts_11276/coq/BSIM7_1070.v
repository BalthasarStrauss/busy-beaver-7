(* BSIM7_1070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658843 ops=87855103 p=10 *)
Lemma bsim_1070_00 : halts (TM_from_str "1RB0RF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855119). vm_cast_no_check (eq_refl (Some true)). Qed.
