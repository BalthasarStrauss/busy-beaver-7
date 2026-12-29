(* BSIM7_12989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31270130555093 ops=25020091 p=12 *)
Lemma bsim_12989_00 : halts (TM_from_str "1RB0LD_0RC0RB_1LD0RG_1RE---_0LF1LE_1RB0LE_1LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25020107). vm_cast_no_check (eq_refl (Some true)). Qed.
