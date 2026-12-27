(* BSIM7_3245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48235884072352 ops=30449899 p=12 *)
Lemma bsim_3245_00 : halts (TM_from_str "1RB1RB_1LC0LE_---1LD_1LE0LG_1RA1RF_0RE0RB_1LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30449915). vm_cast_no_check (eq_refl (Some true)). Qed.
