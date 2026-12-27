(* BSIM7_4899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115290386734999 ops=24315941 p=12 *)
Lemma bsim_4899_00 : halts (TM_from_str "1RB0RA_1LC0RE_1RE1LD_1LE1RA_0LF0RF_1LC1LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24315957). vm_cast_no_check (eq_refl (Some true)). Qed.
