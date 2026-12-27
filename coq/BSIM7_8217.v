(* BSIM7_8217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89173599583015 ops=38410338 p=12 *)
Lemma bsim_8217_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD0RD_0RG1RE_1LA1RF_0LA---_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38410354). vm_cast_no_check (eq_refl (Some true)). Qed.
