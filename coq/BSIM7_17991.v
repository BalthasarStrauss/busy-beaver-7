(* BSIM7_17991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776629450310 ops=22282445 p=12 *)
Lemma bsim_17991_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_0LF0RG_---0RA_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282461). vm_cast_no_check (eq_refl (Some true)). Qed.
