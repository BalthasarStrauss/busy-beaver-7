(* BSIM7_1053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=432308709323809 ops=89623429 p=10 *)
Lemma bsim_1053_00 : halts (TM_from_str "1RB1LD_1LC0LE_1LA1LD_1LE---_1LB1LF_1RG1LE_0RE0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 89623445). vm_cast_no_check (eq_refl (Some true)). Qed.
