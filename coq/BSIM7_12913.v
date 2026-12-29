(* BSIM7_12913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821412000490 ops=39977129 p=8 *)
Lemma bsim_12913_00 : halts (TM_from_str "1RB1LE_1LC1RB_0LD1RD_1LA0RB_0LG0LF_1RC1LE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39977145). vm_cast_no_check (eq_refl (Some true)). Qed.
