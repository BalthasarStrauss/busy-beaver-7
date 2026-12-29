(* BSIM7_1762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3388132487263 ops=4813482 p=12 *)
Lemma bsim_1762_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0RF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4813498). vm_cast_no_check (eq_refl (Some true)). Qed.
