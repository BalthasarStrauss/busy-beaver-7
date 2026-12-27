(* BSIM7_6293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53310165643298 ops=25428131 p=7 *)
Lemma bsim_6293_00 : halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_1LE0LF_1RB---_1LA1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25428147). vm_cast_no_check (eq_refl (Some true)). Qed.
