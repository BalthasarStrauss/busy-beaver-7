(* BSIM7_2777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38085945652358 ops=23388254 p=12 *)
Lemma bsim_2777_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23388270). vm_cast_no_check (eq_refl (Some true)). Qed.
