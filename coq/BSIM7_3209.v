(* BSIM7_3209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123295408804 ops=24882514 p=10 *)
Lemma bsim_3209_00 : halts (TM_from_str "1RB1LF_1LC0RE_1RC0LD_1LA1LD_1RA1LG_---1RE_1RB0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.
