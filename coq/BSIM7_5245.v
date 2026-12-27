(* BSIM7_5245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301709988316 ops=27083432 p=12 *)
Lemma bsim_5245_00 : halts (TM_from_str "1RB0LD_0RC0LE_1RD1LG_1LA1RF_1RA0RE_0LA---_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
