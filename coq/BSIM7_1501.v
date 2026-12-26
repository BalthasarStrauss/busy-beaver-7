(* BSIM7_1501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115290362704789 ops=24315941 p=12 *)
Lemma bsim_1501_00 : halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_1LE1RA_0LF0RF_1LC1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24315957). vm_cast_no_check (eq_refl (Some true)). Qed.
