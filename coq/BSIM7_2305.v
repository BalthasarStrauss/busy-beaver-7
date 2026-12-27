(* BSIM7_2305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6303341416253 ops=32154470 p=12 *)
Lemma bsim_2305_00 : halts (TM_from_str "1RB1RF_1RC1LD_0RD0RG_1LE0RA_1LB0LE_---0RB_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32154486). vm_cast_no_check (eq_refl (Some true)). Qed.
