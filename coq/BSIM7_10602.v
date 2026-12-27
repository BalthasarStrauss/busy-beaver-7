(* BSIM7_10602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43251658066100 ops=28188319 p=10 *)
Lemma bsim_10602_00 : halts (TM_from_str "1RB1RG_0RC1RD_1RD0RA_1LE1LA_1RA1LF_0LB0LE_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28188335). vm_cast_no_check (eq_refl (Some true)). Qed.
