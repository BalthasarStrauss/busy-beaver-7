(* BSIM7_3486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730077660654 ops=22739549 p=12 *)
Lemma bsim_3486_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0LE1LF_1LA0RC_---1LB_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22739565). vm_cast_no_check (eq_refl (Some true)). Qed.
