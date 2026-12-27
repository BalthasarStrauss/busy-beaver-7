(* BSIM7_2967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28733876960609 ops=25281497 p=12 *)
Lemma bsim_2967_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD1RB_0LE1LD_1LF1LG_0LA0LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25281513). vm_cast_no_check (eq_refl (Some true)). Qed.
