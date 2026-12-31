(* BSIM7_18291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24858665411783 ops=22415028 p=9 *)
Lemma bsim_18291_00 : halts (TM_from_str "1RB1LE_1RC---_0RD0LE_1LD0LA_1LF0RG_1LC1LB_0RC0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22415044). vm_cast_no_check (eq_refl (Some true)). Qed.
