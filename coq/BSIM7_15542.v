(* BSIM7_15542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217333790370 ops=20462777 p=12 *)
Lemma bsim_15542_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB1LC_1LA0RF_1RG0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
