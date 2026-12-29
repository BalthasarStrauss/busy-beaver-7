(* BSIM7_12180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538668707510 ops=33065193 p=12 *)
Lemma bsim_12180_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0LB_1LF1LE_---1LD_0LA0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
