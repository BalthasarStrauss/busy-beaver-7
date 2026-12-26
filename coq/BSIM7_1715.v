(* BSIM7_1715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53310165643276 ops=25428131 p=7 *)
Lemma bsim_1715_00 : halts (TM_from_str "1RB0LA_1LC1RC_1RF1LD_1LE0LF_1RD---_1LA1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25428147). vm_cast_no_check (eq_refl (Some true)). Qed.
