(* BSIM7_7566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055911357582208 ops=385773984 p=12 *)
Lemma bsim_7566_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LD0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385774000). vm_cast_no_check (eq_refl (Some true)). Qed.
