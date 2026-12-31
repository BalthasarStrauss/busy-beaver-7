(* BSIM7_16150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241862844547712 ops=20505243 p=12 *)
Lemma bsim_16150_00 : halts (TM_from_str "1RB0RC_1LC0RG_---1LD_1RE0LF_1RA0LF_0LD1LA_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505259). vm_cast_no_check (eq_refl (Some true)). Qed.
