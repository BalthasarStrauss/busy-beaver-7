(* BSIM7_13044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18832968160263 ops=31692282 p=12 *)
Lemma bsim_13044_00 : halts (TM_from_str "1RB0RG_1LC0RA_1LG1LD_1LE---_1RF1LG_0RB1LE_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31692298). vm_cast_no_check (eq_refl (Some true)). Qed.
