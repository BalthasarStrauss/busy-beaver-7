(* BSIM7_2819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102309578383380 ops=35306139 p=4 *)
Lemma bsim_2819_00 : halts (TM_from_str "1RB0RE_1LC0RG_1RD1LD_1RA0LC_1RF1LC_1RD0LE_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35306155). vm_cast_no_check (eq_refl (Some true)). Qed.
