(* BSIM7_15427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61660163162 ops=25854835 p=10 *)
Lemma bsim_15427_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RC0LD_1LA1LD_0RA1RE_1RC1LG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25854851). vm_cast_no_check (eq_refl (Some true)). Qed.
