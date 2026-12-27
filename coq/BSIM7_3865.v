(* BSIM7_3865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082546882437 ops=31969144 p=12 *)
Lemma bsim_3865_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RA1LD_1LE0LF_0LC0RC_1LG---_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31969160). vm_cast_no_check (eq_refl (Some true)). Qed.
