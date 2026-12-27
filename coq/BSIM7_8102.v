(* BSIM7_8102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57708982860478 ops=35666302 p=12 *)
Lemma bsim_8102_00 : halts (TM_from_str "1RB0RE_1LC1LF_1RA0RD_---1LE_1LF0LE_0RG1LE_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666318). vm_cast_no_check (eq_refl (Some true)). Qed.
