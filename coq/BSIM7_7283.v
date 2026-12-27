(* BSIM7_7283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46770095731748 ops=29517233 p=12 *)
Lemma bsim_7283_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RC_1LE0RF_0LA0LE_0LA1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29517249). vm_cast_no_check (eq_refl (Some true)). Qed.
