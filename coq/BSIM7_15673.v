(* BSIM7_15673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301709988288 ops=27083432 p=12 *)
Lemma bsim_15673_00 : halts (TM_from_str "1RB0LD_0RC1LE_1RD0RE_1LA1RG_1LA0RF_1RA1RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
