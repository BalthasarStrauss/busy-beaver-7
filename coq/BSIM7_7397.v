(* BSIM7_7397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39947922428 ops=21218910 p=12 *)
Lemma bsim_7397_00 : halts (TM_from_str "1RB1RE_0LC1RC_1RG1LD_1LE0LF_0RA1LD_1LA1RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21218926). vm_cast_no_check (eq_refl (Some true)). Qed.
