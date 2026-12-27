(* BSIM7_6678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20108336435732 ops=22698919 p=7 *)
Lemma bsim_6678_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LG_1LF0LF_1RB1LE_1LD0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22698935). vm_cast_no_check (eq_refl (Some true)). Qed.
