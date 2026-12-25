(* BSIM7_1145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9689947222770 ops=22135731 p=12 *)
Lemma bsim_1145_00 : halts (TM_from_str "1RB0LF_0RC0RD_1RD---_0RE0LC_1LE1LA_1LA0LG_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22135747). vm_cast_no_check (eq_refl (Some true)). Qed.
