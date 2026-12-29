(* BSIM7_14952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53811985858537 ops=22441036 p=12 *)
Lemma bsim_14952_00 : halts (TM_from_str "1RB1LE_1RC1LB_1RD0RG_1LA1RF_0LF0LE_0RD1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22441052). vm_cast_no_check (eq_refl (Some true)). Qed.
