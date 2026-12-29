(* BSIM7_13529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17383683930201 ops=25576029 p=12 *)
Lemma bsim_13529_00 : halts (TM_from_str "1RB0LB_1LC1RG_1LA0LD_1LE0LF_1LF---_1RG0RF_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25576045). vm_cast_no_check (eq_refl (Some true)). Qed.
