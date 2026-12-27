(* BSIM7_6024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170451830158962 ops=36832943 p=5 *)
Lemma bsim_6024_00 : halts (TM_from_str "1RB1LA_1RC0LC_1RD0LG_1LE1RE_---0LF_1RG0RB_0LA1RF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 36832959). vm_cast_no_check (eq_refl (Some true)). Qed.
