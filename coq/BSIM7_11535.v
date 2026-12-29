(* BSIM7_11535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301709988317 ops=27083432 p=12 *)
Lemma bsim_11535_00 : halts (TM_from_str "1RB0LD_0RC1LE_1RD0RG_1LA1RE_0LA0RF_---1RA_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
