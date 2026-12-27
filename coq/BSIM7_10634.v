(* BSIM7_10634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618530126032 ops=32172693 p=8 *)
Lemma bsim_10634_00 : halts (TM_from_str "1RB1RE_0LC0RF_1LG1LD_1LE---_1RB0RE_0RA1LC_1LF0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32172709). vm_cast_no_check (eq_refl (Some true)). Qed.
