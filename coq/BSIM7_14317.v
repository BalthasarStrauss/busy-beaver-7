(* BSIM7_14317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7640744880424 ops=20909619 p=12 *)
Lemma bsim_14317_00 : halts (TM_from_str "1RB1LE_1LC0RB_0LA0LD_0RA1LG_1LF1LB_0LA1LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20909635). vm_cast_no_check (eq_refl (Some true)). Qed.
