(* BSIM7_9084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20524695980831 ops=22563202 p=12 *)
Lemma bsim_9084_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_1LE0LF_0LA1LE_1LG---_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22563218). vm_cast_no_check (eq_refl (Some true)). Qed.
