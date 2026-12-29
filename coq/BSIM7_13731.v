(* BSIM7_13731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215806 ops=20760798 p=12 *)
Lemma bsim_13731_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LE0LD_0RA1LD_1LF1LE_0LD1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
