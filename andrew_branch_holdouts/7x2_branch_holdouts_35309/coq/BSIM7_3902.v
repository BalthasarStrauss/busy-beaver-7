(* BSIM7_3902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67240837115170 ops=35243891 p=12 *)
Lemma bsim_3902_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA1RD_0LE0LF_1LA0RF_1LC1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243907). vm_cast_no_check (eq_refl (Some true)). Qed.
