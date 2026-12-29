(* BSIM7_12222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106341587956 ops=38971799 p=9 *)
Lemma bsim_12222_00 : halts (TM_from_str "1RB---_1LC0LE_0RG1LD_0LE1LB_1LF0RC_1LA0LD_1RE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38971815). vm_cast_no_check (eq_refl (Some true)). Qed.
