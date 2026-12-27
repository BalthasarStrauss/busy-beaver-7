(* BSIM7_2247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516778 ops=31509899 p=7 *)
Lemma bsim_2247_00 : halts (TM_from_str "1RB0LF_1LB1RC_0RE1LD_1LA0RD_0LD0LG_0LC1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
