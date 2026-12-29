(* BSIM7_12659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72292655459 ops=26182038 p=12 *)
Lemma bsim_12659_00 : halts (TM_from_str "1RB0RG_1RC---_0RD0RA_0LE1RA_1LF1LD_0LA1LD_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26182054). vm_cast_no_check (eq_refl (Some true)). Qed.
