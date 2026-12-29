(* BSIM7_13620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65578815291 ops=21594640 p=12 *)
Lemma bsim_13620_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LA1LF_1RC1LE_1LG0LC_1LD0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21594656). vm_cast_no_check (eq_refl (Some true)). Qed.
