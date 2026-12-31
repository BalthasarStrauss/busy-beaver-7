(* BSIM7_18329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34939185774220 ops=22830287 p=12 *)
Lemma bsim_18329_00 : halts (TM_from_str "1RB1LF_1LC1RD_1RE1LA_0RG0RC_0RF0RA_1RA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22830303). vm_cast_no_check (eq_refl (Some true)). Qed.
