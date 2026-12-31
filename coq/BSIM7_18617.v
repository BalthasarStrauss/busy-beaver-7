(* BSIM7_18617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46800956037171 ops=23926451 p=12 *)
Lemma bsim_18617_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0LD_1LE1LF_1RF0LE_1RG1LE_0LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926467). vm_cast_no_check (eq_refl (Some true)). Qed.
