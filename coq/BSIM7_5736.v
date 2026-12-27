(* BSIM7_5736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107729684340 ops=22268995 p=11 *)
Lemma bsim_5736_00 : halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1RA1LE_1LD0LF_1LG1LD_0LD0LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22269011). vm_cast_no_check (eq_refl (Some true)). Qed.
