(* BSIM7_8810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70565389342120 ops=40642123 p=8 *)
Lemma bsim_8810_00 : halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_1RE0LC_0RA0RE_0LD0RC_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40642139). vm_cast_no_check (eq_refl (Some true)). Qed.
