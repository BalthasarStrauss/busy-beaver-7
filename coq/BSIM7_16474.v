(* BSIM7_16474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52401686279275 ops=21494960 p=7 *)
Lemma bsim_16474_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD1LA_1LE0LD_1LF---_0RG0LE_0RA0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21494976). vm_cast_no_check (eq_refl (Some true)). Qed.
