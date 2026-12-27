(* BSIM7_5472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33385723801029 ops=34702772 p=12 *)
Lemma bsim_5472_00 : halts (TM_from_str "1RB1LB_1RC0LA_0LD1RE_1RG0RE_1LA1RF_0RA1RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34702788). vm_cast_no_check (eq_refl (Some true)). Qed.
