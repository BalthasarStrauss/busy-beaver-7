(* BSIM7_8240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225819873866415 ops=38550270 p=12 *)
Lemma bsim_8240_00 : halts (TM_from_str "1RB1LC_1RC1LB_1LD0RC_0LF1LE_---1LF_1RG0LG_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38550286). vm_cast_no_check (eq_refl (Some true)). Qed.
