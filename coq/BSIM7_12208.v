(* BSIM7_12208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216839964660354 ops=38140580 p=9 *)
Lemma bsim_12208_00 : halts (TM_from_str "1RB0LC_0RC0RC_1LD1RE_1LA0LG_0RF---_0RA1RA_0LD0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38140596). vm_cast_no_check (eq_refl (Some true)). Qed.
