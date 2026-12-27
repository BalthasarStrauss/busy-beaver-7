(* BSIM7_3359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63391660595940 ops=38515587 p=10 *)
Lemma bsim_3359_00 : halts (TM_from_str "1RB1LF_1RC0RE_0RD1RD_1LE1RG_0RA1RB_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38515603). vm_cast_no_check (eq_refl (Some true)). Qed.
