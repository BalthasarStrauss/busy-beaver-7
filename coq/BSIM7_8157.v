(* BSIM7_8157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198118487101025 ops=37183592 p=10 *)
Lemma bsim_8157_00 : halts (TM_from_str "1RB1LE_1LC1LD_1LD0LC_1RA1LB_1RG0LF_1RE0RA_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37183608). vm_cast_no_check (eq_refl (Some true)). Qed.
