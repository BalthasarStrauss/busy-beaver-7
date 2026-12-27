(* BSIM7_10984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127254963273 ops=46459098 p=12 *)
Lemma bsim_10984_00 : halts (TM_from_str "1RB0LD_1RC0RG_1RD0RB_1RE1LD_1LE1LF_---1RC_1LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46459114). vm_cast_no_check (eq_refl (Some true)). Qed.
