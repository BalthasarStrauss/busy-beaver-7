(* BSIM7_13919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668936258 ops=23029703 p=12 *)
Lemma bsim_13919_00 : halts (TM_from_str "1RB1RC_1LC0RA_1RD1LC_---1RE_0RG0LF_1RA1LE_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
