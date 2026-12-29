(* BSIM7_1422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367656010809 ops=2392278 p=12 *)
Lemma bsim_1422_00 : halts (TM_from_str "1RB1RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2392294). vm_cast_no_check (eq_refl (Some true)). Qed.
