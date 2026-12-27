(* BSIM7_9945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52396366016232 ops=43477088 p=8 *)
Lemma bsim_9945_00 : halts (TM_from_str "1RB1LG_1LC1RE_1RF0LD_1LA1RB_0RB1RE_---1RD_1LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43477104). vm_cast_no_check (eq_refl (Some true)). Qed.
