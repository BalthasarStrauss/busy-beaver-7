(* BSIM7_18195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38762169020494 ops=21872869 p=7 *)
Lemma bsim_18195_00 : halts (TM_from_str "1RB1LE_1RC0LD_1LD1RE_1LB0LD_0RF0RG_0RA1RC_0LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21872885). vm_cast_no_check (eq_refl (Some true)). Qed.
