(* BSIM7_7208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13027943550023 ops=36653869 p=12 *)
Lemma bsim_7208_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD---_1LA1LD_0RA1RF_0RG0RD_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36653885). vm_cast_no_check (eq_refl (Some true)). Qed.
