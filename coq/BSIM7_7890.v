(* BSIM7_7890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=236517736961221 ops=33238767 p=10 *)
Lemma bsim_7890_00 : halts (TM_from_str "1RB0LG_0RC---_1LD0RE_1LE0RF_0LA0LF_0RD1RA_0RD1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33238783). vm_cast_no_check (eq_refl (Some true)). Qed.
