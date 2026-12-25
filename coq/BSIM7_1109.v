(* BSIM7_1109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31645395789236 ops=21488125 p=12 *)
Lemma bsim_1109_00 : halts (TM_from_str "1RB1LD_1LC1RF_1LA0RA_0LE---_1LF0LC_0LC1LG_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21488141). vm_cast_no_check (eq_refl (Some true)). Qed.
