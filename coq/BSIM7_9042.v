(* BSIM7_9042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163449571234 ops=41411843 p=12 *)
Lemma bsim_9042_00 : halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC0LD_0RF1RE_1RA1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.
