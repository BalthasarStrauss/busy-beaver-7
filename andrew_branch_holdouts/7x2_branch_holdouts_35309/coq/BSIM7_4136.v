(* BSIM7_4136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302708468067 ops=44626440 p=12 *)
Lemma bsim_4136_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_0RE1RA_0LF0LG_1LA0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44626456). vm_cast_no_check (eq_refl (Some true)). Qed.
