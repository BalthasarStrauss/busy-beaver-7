(* BSIM7_7511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59130298873 ops=23395413 p=9 *)
Lemma bsim_7511_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_1LA1LE_0LC0RA_1RA0LG_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23395429). vm_cast_no_check (eq_refl (Some true)). Qed.
