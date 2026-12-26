(* BSIM7_1709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23152953861428 ops=25338085 p=12 *)
Lemma bsim_1709_00 : halts (TM_from_str "1RB---_1LC0RG_0LA0LD_0LE1LF_1RA0RA_1LD0LB_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25338101). vm_cast_no_check (eq_refl (Some true)). Qed.
