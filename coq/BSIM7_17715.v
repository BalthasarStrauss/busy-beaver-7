(* BSIM7_17715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18252958562 ops=21622837 p=7 *)
Lemma bsim_17715_00 : halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA0LB_1RB0RG_0RC1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21622853). vm_cast_no_check (eq_refl (Some true)). Qed.
