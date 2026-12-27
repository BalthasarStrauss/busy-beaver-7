(* BSIM7_8935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=396271576245333 ops=41102128 p=12 *)
Lemma bsim_8935_00 : halts (TM_from_str "1RB---_1LC0LD_1LA0LB_0LB0RE_1RE1LF_1LD0RG_1RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41102144). vm_cast_no_check (eq_refl (Some true)). Qed.
