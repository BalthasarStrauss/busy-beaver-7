(* BSIM7_222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1407375101657837 ops=69239301 p=12 *)
Lemma bsim_222_00 : halts (TM_from_str "1RB0RD_1LC1LD_0LD1LB_1LE1RA_1LF0LA_1LG0LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69239317). vm_cast_no_check (eq_refl (Some true)). Qed.
