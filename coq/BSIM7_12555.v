(* BSIM7_12555.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61863439282 ops=36462956 p=8 *)
Lemma bsim_12555_00 : halts (TM_from_str "1RB0RA_1RC1RD_1LD1RF_1RA0LE_1LC0LC_1LE0RG_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36462972). vm_cast_no_check (eq_refl (Some true)). Qed.
