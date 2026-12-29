(* BSIM7_12150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46608874436 ops=28733682 p=12 *)
Lemma bsim_12150_00 : halts (TM_from_str "1RB1LA_1RC1RD_0LA1RE_0RF0LC_1RC1LF_---0LG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28733698). vm_cast_no_check (eq_refl (Some true)). Qed.
