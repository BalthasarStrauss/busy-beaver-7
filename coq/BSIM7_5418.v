(* BSIM7_5418.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86835001238 ops=29265335 p=12 *)
Lemma bsim_5418_00 : halts (TM_from_str "1RB0LD_1RC1LA_0RD0RE_1LE0RF_0LA1RG_0LB1LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29265351). vm_cast_no_check (eq_refl (Some true)). Qed.
