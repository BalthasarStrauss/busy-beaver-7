(* BSIM7_2457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28574677100 ops=16443242 p=4 *)
Lemma bsim_2457_00 : halts (TM_from_str "1RB---_1LC1LA_0LE0RD_1LE0RB_1LF0LG_1RG0LD_0RC0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 16443258). vm_cast_no_check (eq_refl (Some true)). Qed.
