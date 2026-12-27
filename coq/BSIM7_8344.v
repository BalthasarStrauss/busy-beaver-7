(* BSIM7_8344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57115375134 ops=39144306 p=8 *)
Lemma bsim_8344_00 : halts (TM_from_str "1RB0LE_1LC0RA_0RA1LD_1LA0LG_1RA1LF_---1LB_0LC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39144322). vm_cast_no_check (eq_refl (Some true)). Qed.
