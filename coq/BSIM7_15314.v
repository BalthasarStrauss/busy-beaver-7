(* BSIM7_15314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31068934329483 ops=22828000 p=12 *)
Lemma bsim_15314_00 : halts (TM_from_str "1RB0LA_1RC0RE_0LC0LD_1LA1LD_---1RF_0RG0RA_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22828016). vm_cast_no_check (eq_refl (Some true)). Qed.
