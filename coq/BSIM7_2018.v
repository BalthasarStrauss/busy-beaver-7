(* BSIM7_2018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74837675638165 ops=29055115 p=12 *)
Lemma bsim_2018_00 : halts (TM_from_str "1RB0LG_1RC0RA_1RD0LF_0RE0RB_1LB0RF_---1LA_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29055131). vm_cast_no_check (eq_refl (Some true)). Qed.
