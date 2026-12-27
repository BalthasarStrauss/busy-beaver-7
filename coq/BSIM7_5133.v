(* BSIM7_5133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72085876256285 ops=25753121 p=4 *)
Lemma bsim_5133_00 : halts (TM_from_str "1RB0LD_0LC1RF_1LE0RD_1LB---_1LF0LA_1RG0RF_1RC0RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25753137). vm_cast_no_check (eq_refl (Some true)). Qed.
