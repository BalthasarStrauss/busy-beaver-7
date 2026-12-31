(* BSIM7_17083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140848933052 ops=23037651 p=10 *)
Lemma bsim_17083_00 : halts (TM_from_str "1RB0RG_1RC1RE_1RD0RC_0LE0RF_1RA0LD_1LD1RB_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23037667). vm_cast_no_check (eq_refl (Some true)). Qed.
