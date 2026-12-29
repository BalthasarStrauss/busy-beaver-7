(* BSIM7_6196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500274788048634 ops=96474317 p=12 *)
Lemma bsim_6196_00 : halts (TM_from_str "1RB0RA_1LC0LF_---0RD_1RA1LE_1LF1LG_0LD0RD_0LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96474333). vm_cast_no_check (eq_refl (Some true)). Qed.
