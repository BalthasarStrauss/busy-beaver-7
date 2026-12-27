(* BSIM7_5991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082507735263 ops=31642908 p=12 *)
Lemma bsim_5991_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RE0RF_0RB0LB_1RG1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31642924). vm_cast_no_check (eq_refl (Some true)). Qed.
