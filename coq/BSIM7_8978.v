(* BSIM7_8978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106421847463 ops=41286278 p=12 *)
Lemma bsim_8978_00 : halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1RC0LA_1RA1LF_0LD0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41286294). vm_cast_no_check (eq_refl (Some true)). Qed.
