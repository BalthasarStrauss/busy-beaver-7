(* BSIM7_16008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124554123750464 ops=25043074 p=12 *)
Lemma bsim_16008_00 : halts (TM_from_str "1RB1RG_1LC0RB_1RF1LD_1LE1RB_1LA0LE_0RA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25043090). vm_cast_no_check (eq_refl (Some true)). Qed.
