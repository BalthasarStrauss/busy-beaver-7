(* BSIM7_13558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112401645910 ops=29352821 p=12 *)
Lemma bsim_13558_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD1LF_1LE1LD_0RF0LB_---1RE_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29352837). vm_cast_no_check (eq_refl (Some true)). Qed.
