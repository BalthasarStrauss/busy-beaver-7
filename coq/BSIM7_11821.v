(* BSIM7_11821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118747299840667 ops=26763661 p=12 *)
Lemma bsim_11821_00 : halts (TM_from_str "1RB1RA_0RC1RE_1LD0RA_0LE1LC_0RF0LC_0LG1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26763677). vm_cast_no_check (eq_refl (Some true)). Qed.
