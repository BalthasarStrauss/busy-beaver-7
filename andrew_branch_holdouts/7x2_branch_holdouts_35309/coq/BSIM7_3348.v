(* BSIM7_3348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152716747354 ops=29877760 p=12 *)
Lemma bsim_3348_00 : halts (TM_from_str "1RB1RD_1RC0LG_1LD0RA_1RE0LD_0RF0RG_0LC1RB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29877776). vm_cast_no_check (eq_refl (Some true)). Qed.
