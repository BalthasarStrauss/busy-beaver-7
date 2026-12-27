(* BSIM7_5881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2408044606894 ops=36845128 p=6 *)
Lemma bsim_5881_00 : halts (TM_from_str "1RB0LF_1RC0RF_1RD0LG_0RE1RA_1LF---_1LC0RA_1LC1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36845144). vm_cast_no_check (eq_refl (Some true)). Qed.
