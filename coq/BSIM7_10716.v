(* BSIM7_10716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219902577218297 ops=44892338 p=12 *)
Lemma bsim_10716_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1RB---_0RG0LC_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44892354). vm_cast_no_check (eq_refl (Some true)). Qed.
