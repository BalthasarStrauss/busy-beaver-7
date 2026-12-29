(* BSIM7_2358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10885729445 ops=14439988 p=8 *)
Lemma bsim_2358_00 : halts (TM_from_str "1RB0LF_1LC1RC_0RA0LD_1LE1LA_1LC0LE_1RG0LG_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14440004). vm_cast_no_check (eq_refl (Some true)). Qed.
