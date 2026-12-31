(* BSIM7_15683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301591525468 ops=27083432 p=12 *)
Lemma bsim_15683_00 : halts (TM_from_str "1RB0LE_0RC0LF_1RD0RF_1LA1RG_1LA0LD_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
