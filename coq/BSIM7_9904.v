(* BSIM7_9904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124166027840098 ops=43289475 p=6 *)
Lemma bsim_9904_00 : halts (TM_from_str "1RB0LC_1LC0RB_0RG0LD_1RE---_1LF0LE_1LA0LE_1LB1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43289491). vm_cast_no_check (eq_refl (Some true)). Qed.
