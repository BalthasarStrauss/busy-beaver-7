(* BSIM7_1101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231363 ops=21212258 p=12 *)
Lemma bsim_1101_00 : halts (TM_from_str "1RB1LC_0LC---_0LF0LD_1RE1RF_0LA1RD_0RD1LG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
