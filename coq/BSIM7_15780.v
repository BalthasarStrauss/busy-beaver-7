(* BSIM7_15780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26831537108272 ops=22201067 p=12 *)
Lemma bsim_15780_00 : halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_1RA0LF_1RC0RA_0LA1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22201083). vm_cast_no_check (eq_refl (Some true)). Qed.
