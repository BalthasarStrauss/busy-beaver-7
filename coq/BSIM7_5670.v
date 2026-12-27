(* BSIM7_5670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144753661154125 ops=35888781 p=12 *)
Lemma bsim_5670_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LD0RA_1LF1LE_0LG0LA_---1RA_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
