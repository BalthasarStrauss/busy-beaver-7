(* BSIM7_11445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218299735325 ops=47408748 p=12 *)
Lemma bsim_11445_00 : halts (TM_from_str "1RB1LF_1RC0LG_1RD0RC_1LE0LA_1LB0LD_1RB1LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47408764). vm_cast_no_check (eq_refl (Some true)). Qed.
