(* BSIM7_4314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013490755428 ops=25391964 p=12 *)
Lemma bsim_4314_00 : halts (TM_from_str "1RB0RA_1RC0RF_0RD0LG_0RE1LE_1LF---_0LA1RF_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25391980). vm_cast_no_check (eq_refl (Some true)). Qed.
