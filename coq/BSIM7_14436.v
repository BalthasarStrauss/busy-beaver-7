(* BSIM7_14436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546782506600 ops=22329949 p=12 *)
Lemma bsim_14436_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LC0LB_1LF0LF_1RA1LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22329965). vm_cast_no_check (eq_refl (Some true)). Qed.
