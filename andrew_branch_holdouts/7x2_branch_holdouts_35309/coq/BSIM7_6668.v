(* BSIM7_6668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10004626748 ops=176068679 p=11 *)
Lemma bsim_6668_00 : halts (TM_from_str "1RB0RF_1RC---_1RD1LF_1LE0RG_0RF0LE_1LG1RA_0LA0LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 176068695). vm_cast_no_check (eq_refl (Some true)). Qed.
