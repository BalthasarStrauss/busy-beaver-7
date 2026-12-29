(* BSIM7_6124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147979509379 ops=89936306 p=8 *)
Lemma bsim_6124_00 : halts (TM_from_str "1RB---_1RC1RB_1LD1RG_0RA0LE_1LD0LF_1RG1LF_1RB0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 89936322). vm_cast_no_check (eq_refl (Some true)). Qed.
