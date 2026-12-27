(* BSIM7_6412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20264094898 ops=24488859 p=9 *)
Lemma bsim_6412_00 : halts (TM_from_str "1RB0LF_1RC1RG_1LC1RD_1RA1LE_0LF0LE_1LD1LA_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24488875). vm_cast_no_check (eq_refl (Some true)). Qed.
