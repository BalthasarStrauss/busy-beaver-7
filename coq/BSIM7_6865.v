(* BSIM7_6865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49010209431027 ops=29035491 p=12 *)
Lemma bsim_6865_00 : halts (TM_from_str "1RB0LG_1RC1RF_0LD0RC_1RA1LE_0LC0LB_1LE0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29035507). vm_cast_no_check (eq_refl (Some true)). Qed.
