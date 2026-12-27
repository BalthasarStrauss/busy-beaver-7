(* BSIM7_9721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83598112180093 ops=40763507 p=12 *)
Lemma bsim_9721_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LC_0LF0RF_1LA0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40763523). vm_cast_no_check (eq_refl (Some true)). Qed.
