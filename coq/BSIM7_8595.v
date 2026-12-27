(* BSIM7_8595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48050238327370 ops=29898486 p=12 *)
Lemma bsim_8595_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0RD1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29898502). vm_cast_no_check (eq_refl (Some true)). Qed.
