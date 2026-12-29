(* BSIM7_12403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127150455927 ops=40025925 p=12 *)
Lemma bsim_12403_00 : halts (TM_from_str "1RB1LD_1RC0LA_0LA0RG_1RE1LA_---0RF_1RB1RC_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40025941). vm_cast_no_check (eq_refl (Some true)). Qed.
