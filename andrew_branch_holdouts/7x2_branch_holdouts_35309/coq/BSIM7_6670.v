(* BSIM7_6670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10560439336 ops=176068679 p=11 *)
Lemma bsim_6670_00 : halts (TM_from_str "1RB0RG_1RC---_1RD1LG_1LE0RF_1RF0LE_0LA0LD_1LF1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 176068695). vm_cast_no_check (eq_refl (Some true)). Qed.
