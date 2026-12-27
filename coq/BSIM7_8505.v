(* BSIM7_8505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90647412314793 ops=40179141 p=10 *)
Lemma bsim_8505_00 : halts (TM_from_str "1RB1RC_1LC1RG_1LD0LB_1RE1LG_0RF0RE_0LG1RE_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40179157). vm_cast_no_check (eq_refl (Some true)). Qed.
