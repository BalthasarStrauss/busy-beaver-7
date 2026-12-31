(* BSIM7_16777.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453729666 ops=23029761 p=12 *)
Lemma bsim_16777_00 : halts (TM_from_str "1RB0LB_1LA1LC_---1RD_0LE1RD_1LB1RF_1LG0RE_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
