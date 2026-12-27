(* BSIM7_9673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99590710637612 ops=31518093 p=7 *)
Lemma bsim_9673_00 : halts (TM_from_str "1RB0LF_0LC0LC_1LA1RD_1RE---_0RB1LG_0LE1LC_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
