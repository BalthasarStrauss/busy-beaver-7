(* BSIM7_16896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257585413977156 ops=23358457 p=12 *)
Lemma bsim_16896_00 : halts (TM_from_str "1RB0LF_1RC0RC_0LD0RC_0RA1RE_1LA0RA_0LC1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23358473). vm_cast_no_check (eq_refl (Some true)). Qed.
