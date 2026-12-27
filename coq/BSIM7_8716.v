(* BSIM7_8716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245731660068971 ops=40474418 p=12 *)
Lemma bsim_8716_00 : halts (TM_from_str "1RB---_1LC0RC_1LD1RC_0LE1RB_1RF0LB_1LG1LB_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40474434). vm_cast_no_check (eq_refl (Some true)). Qed.
