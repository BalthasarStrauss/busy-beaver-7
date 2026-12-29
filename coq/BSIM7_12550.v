(* BSIM7_12550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=422212699951372 ops=35790915 p=12 *)
Lemma bsim_12550_00 : halts (TM_from_str "1RB0RE_0RC0RG_1LD1RD_1RA1LE_1LC0LF_1RA1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35790931). vm_cast_no_check (eq_refl (Some true)). Qed.
