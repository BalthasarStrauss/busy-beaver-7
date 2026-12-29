(* BSIM7_12698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773924807521 ops=30254034 p=12 *)
Lemma bsim_12698_00 : halts (TM_from_str "1RB0RA_0RC0RA_0LD0LG_1LE0RG_1RB0LF_1RC1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254050). vm_cast_no_check (eq_refl (Some true)). Qed.
