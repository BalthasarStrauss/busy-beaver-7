(* BSIM7_6099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806096475288 ops=22396330 p=12 *)
Lemma bsim_6099_00 : halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_1RE0RE_0RF0LF_1LD0RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22396346). vm_cast_no_check (eq_refl (Some true)). Qed.
