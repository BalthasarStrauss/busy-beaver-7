(* BSIM7_7464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48150585296 ops=22690845 p=12 *)
Lemma bsim_7464_00 : halts (TM_from_str "1RB0RD_1LB1RC_1RG1LD_1LF1LE_0LD0LA_0RF1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22690861). vm_cast_no_check (eq_refl (Some true)). Qed.
