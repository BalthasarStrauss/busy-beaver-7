(* BSIM7_8834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=243330638328 ops=40733233 p=12 *)
Lemma bsim_8834_00 : halts (TM_from_str "1RB0LB_0LC0LD_1RC1LD_1LE1RG_1LF1LA_1LB---_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40733249). vm_cast_no_check (eq_refl (Some true)). Qed.
