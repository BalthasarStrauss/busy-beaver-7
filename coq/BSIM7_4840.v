(* BSIM7_4840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51099952136795 ops=30723880 p=12 *)
Lemma bsim_4840_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA0RF_0LD0LG_1LC---_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30723896). vm_cast_no_check (eq_refl (Some true)). Qed.
