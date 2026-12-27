(* BSIM7_2784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93060931913 ops=34914883 p=12 *)
Lemma bsim_2784_00 : halts (TM_from_str "1RB1LD_1RC0RF_0RD1RA_1RE0LA_0LA1LE_0RG0RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34914899). vm_cast_no_check (eq_refl (Some true)). Qed.
