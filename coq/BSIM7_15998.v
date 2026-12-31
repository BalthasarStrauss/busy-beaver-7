(* BSIM7_15998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199517024449768 ops=24009959 p=12 *)
Lemma bsim_15998_00 : halts (TM_from_str "1RB0RD_1RC0RE_1LA0RF_0LA1LE_1LC0RA_1RG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24009975). vm_cast_no_check (eq_refl (Some true)). Qed.
