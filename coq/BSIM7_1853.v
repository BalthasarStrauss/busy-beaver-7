(* BSIM7_1853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110829189643349 ops=26999211 p=9 *)
Lemma bsim_1853_00 : halts (TM_from_str "1RB1RC_1RC0LC_1LD0RA_1RA0LE_1LG0LF_1LC---_0RE0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26999227). vm_cast_no_check (eq_refl (Some true)). Qed.
