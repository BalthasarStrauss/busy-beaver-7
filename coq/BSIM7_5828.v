(* BSIM7_5828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109409208012753 ops=33896576 p=12 *)
Lemma bsim_5828_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD0RE_1LA0LB_0RF0LE_0LD1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33896592). vm_cast_no_check (eq_refl (Some true)). Qed.
