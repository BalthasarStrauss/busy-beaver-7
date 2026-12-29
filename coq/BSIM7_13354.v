(* BSIM7_13354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61533143769 ops=26317427 p=12 *)
Lemma bsim_13354_00 : halts (TM_from_str "1RB0RE_1LC1RA_---1RD_0RC0RE_1LE1LF_0LG1LF_1LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317443). vm_cast_no_check (eq_refl (Some true)). Qed.
