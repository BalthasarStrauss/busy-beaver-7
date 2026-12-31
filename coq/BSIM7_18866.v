(* BSIM7_18866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301549491101 ops=25172760 p=12 *)
Lemma bsim_18866_00 : halts (TM_from_str "1RB0LG_1LC0RF_0LD0RD_1LA0LE_1LB0LF_1RB0RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
