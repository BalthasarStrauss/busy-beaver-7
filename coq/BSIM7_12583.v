(* BSIM7_12583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74878373010244 ops=40701527 p=7 *)
Lemma bsim_12583_00 : halts (TM_from_str "1RB1LF_1RC0RE_0LD1RE_0LE0RD_1LA0RF_1LG0RF_1LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40701543). vm_cast_no_check (eq_refl (Some true)). Qed.
