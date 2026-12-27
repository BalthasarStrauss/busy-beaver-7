(* BSIM7_2631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73892875295593 ops=33127104 p=12 *)
Lemma bsim_2631_00 : halts (TM_from_str "1RB1LA_1RC0LE_0LD0RF_0RE1LE_1RA0LA_1RD0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33127120). vm_cast_no_check (eq_refl (Some true)). Qed.
