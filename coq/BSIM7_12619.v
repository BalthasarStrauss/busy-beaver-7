(* BSIM7_12619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28787930910713 ops=20625782 p=12 *)
Lemma bsim_12619_00 : halts (TM_from_str "1RB1LG_1LC1LF_0LE0LD_1LE1RB_1RF0LA_1RD0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625798). vm_cast_no_check (eq_refl (Some true)). Qed.
