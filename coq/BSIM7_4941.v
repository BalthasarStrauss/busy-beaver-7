(* BSIM7_4941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3414707151448 ops=29811501 p=10 *)
Lemma bsim_4941_00 : halts (TM_from_str "1RB0RA_1RC1LC_1RD1RA_1RE0RG_1LF0LF_0RD0LE_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29811517). vm_cast_no_check (eq_refl (Some true)). Qed.
