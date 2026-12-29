(* BSIM7_7466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27715075809 ops=350268835 p=11 *)
Lemma bsim_7466_00 : halts (TM_from_str "1RB0RG_1RC---_1RD0RG_1LE0RF_1RF0LE_0LA1LE_1LF1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 350268851). vm_cast_no_check (eq_refl (Some true)). Qed.
