(* BSIM7_10638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20757222215578 ops=32548124 p=12 *)
Lemma bsim_10638_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RA_1LE1RA_0LA0LE_1LC0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32548140). vm_cast_no_check (eq_refl (Some true)). Qed.
