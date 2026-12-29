(* BSIM7_11541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80105214189869 ops=28403681 p=12 *)
Lemma bsim_11541_00 : halts (TM_from_str "1RB0LD_0RC0RA_1LC0RD_0RG1LE_0LF0RA_1RA0LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28403697). vm_cast_no_check (eq_refl (Some true)). Qed.
