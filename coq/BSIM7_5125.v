(* BSIM7_5125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109899519967 ops=25035485 p=12 *)
Lemma bsim_5125_00 : halts (TM_from_str "1RB0LB_0RC0LG_1RD0RF_1LE0LF_0LA1LD_0LE0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25035501). vm_cast_no_check (eq_refl (Some true)). Qed.
