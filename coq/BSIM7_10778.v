(* BSIM7_10778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302653068767 ops=45241943 p=12 *)
Lemma bsim_10778_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LG---_0RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45241959). vm_cast_no_check (eq_refl (Some true)). Qed.
