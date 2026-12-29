(* BSIM7_1028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179016957915 ops=2128998 p=12 *)
Lemma bsim_1028_00 : halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LC0LD_0RF0LF_1LD1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2129014). vm_cast_no_check (eq_refl (Some true)). Qed.
