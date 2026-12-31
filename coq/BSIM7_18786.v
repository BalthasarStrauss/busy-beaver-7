(* BSIM7_18786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123294914508 ops=24882514 p=10 *)
Lemma bsim_18786_00 : halts (TM_from_str "1RB1RE_1LC0RE_1RC0LD_1LA1LD_1RF1LF_1RB1LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
