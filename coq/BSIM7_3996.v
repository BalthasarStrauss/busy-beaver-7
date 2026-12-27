(* BSIM7_3996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89393898386543 ops=33165226 p=12 *)
Lemma bsim_3996_00 : halts (TM_from_str "1RB---_0LC0RB_1RG1LD_1LE0LG_0RE0LF_1LC1RD_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33165242). vm_cast_no_check (eq_refl (Some true)). Qed.
