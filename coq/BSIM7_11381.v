(* BSIM7_11381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=277181039121536 ops=47146520 p=12 *)
Lemma bsim_11381_00 : halts (TM_from_str "1RB1LC_1RC0RE_0LA0LD_1LA1LD_1LB0RF_---0RG_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47146536). vm_cast_no_check (eq_refl (Some true)). Qed.
