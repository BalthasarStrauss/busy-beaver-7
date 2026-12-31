(* BSIM7_18702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013463963085 ops=24311466 p=12 *)
Lemma bsim_18702_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD1LF_1LA---_0LA1LE_0LG1RF_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24311482). vm_cast_no_check (eq_refl (Some true)). Qed.
