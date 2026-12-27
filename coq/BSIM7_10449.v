(* BSIM7_10449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=326592759818143 ops=44564143 p=12 *)
Lemma bsim_10449_00 : halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_0LE0LD_1LA0RF_0LB0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44564159). vm_cast_no_check (eq_refl (Some true)). Qed.
