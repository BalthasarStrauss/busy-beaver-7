(* BSIM7_12310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17814377723550 ops=26695237 p=10 *)
Lemma bsim_12310_00 : halts (TM_from_str "1RB0LA_1RC0LF_0RD1LA_1RE0RA_1RF1RA_0LC0LG_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26695253). vm_cast_no_check (eq_refl (Some true)). Qed.
