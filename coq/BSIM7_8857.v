(* BSIM7_8857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922095337911 ops=40824850 p=8 *)
Lemma bsim_8857_00 : halts (TM_from_str "1RB1LF_0RC1RA_1LB1RD_0LE0RC_0LA0RF_1RC1LG_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40824866). vm_cast_no_check (eq_refl (Some true)). Qed.
