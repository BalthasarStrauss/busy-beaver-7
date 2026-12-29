(* BSIM7_14087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58816085714145 ops=23591546 p=12 *)
Lemma bsim_14087_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0LG_0LF1LB_1RF1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23591562). vm_cast_no_check (eq_refl (Some true)). Qed.
