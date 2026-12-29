(* BSIM7_12341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8016868640613 ops=30555142 p=8 *)
Lemma bsim_12341_00 : halts (TM_from_str "1RB1LF_1LC0RE_1RG0LD_1LA1LB_1RB0RE_0LE---_0RF0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30555158). vm_cast_no_check (eq_refl (Some true)). Qed.
