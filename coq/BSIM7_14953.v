(* BSIM7_14953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16012027971945 ops=22520163 p=7 *)
Lemma bsim_14953_00 : halts (TM_from_str "1RB1LF_1RC---_0LD1LA_1RE1RD_1LA0RD_1LD1LG_1LC0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22520179). vm_cast_no_check (eq_refl (Some true)). Qed.
