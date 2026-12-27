(* BSIM7_3923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44711698675624 ops=23542350 p=12 *)
Lemma bsim_3923_00 : halts (TM_from_str "1RB0LF_0RC0RA_1RD1LE_0LC0RB_0RF1LF_1LD1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23542366). vm_cast_no_check (eq_refl (Some true)). Qed.
