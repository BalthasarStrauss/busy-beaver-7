(* BSIM7_11222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3753499060295 ops=46591950 p=12 *)
Lemma bsim_11222_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_---0LE_1LG1LF_1RB1LE_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46591966). vm_cast_no_check (eq_refl (Some true)). Qed.
