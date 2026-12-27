(* BSIM7_10584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47144419496209 ops=25893774 p=12 *)
Lemma bsim_10584_00 : halts (TM_from_str "1RB1LC_1RC---_0LD1LF_0LE1LE_0LA1RE_1RG0RF_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25893790). vm_cast_no_check (eq_refl (Some true)). Qed.
