(* BSIM7_18441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36602026885 ops=23227628 p=12 *)
Lemma bsim_18441_00 : halts (TM_from_str "1RB1RD_1LC0RC_0LE1RD_---1LE_1RA0LF_1LC1RG_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
