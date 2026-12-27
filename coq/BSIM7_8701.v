(* BSIM7_8701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136184008660146 ops=40421309 p=8 *)
Lemma bsim_8701_00 : halts (TM_from_str "1RB0RF_1LC1LG_1RF0LD_0RE1LF_1LC0LB_1LE1RA_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40421325). vm_cast_no_check (eq_refl (Some true)). Qed.
