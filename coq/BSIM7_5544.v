(* BSIM7_5544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33365210240477 ops=22752603 p=7 *)
Lemma bsim_5544_00 : halts (TM_from_str "1RB---_1LC1RD_1LE1RD_0RC1RE_1LF0RE_1LA1LG_0LB0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22752619). vm_cast_no_check (eq_refl (Some true)). Qed.
