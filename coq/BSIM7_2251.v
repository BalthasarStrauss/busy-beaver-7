(* BSIM7_2251.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2251) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2317281681210 ops=31514393 p=12 *)
Lemma bsim_2251_00 : halts (TM_from_str "1RB0RB_0RC1RA_1LD0RG_0LE---_1LF0LC_1RG0LB_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31514409). vm_cast_no_check (eq_refl (Some true)). Qed.
