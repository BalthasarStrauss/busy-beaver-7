(* BSIM7_15937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22422116999819 ops=27770891 p=12 *)
Lemma bsim_15937_00 : halts (TM_from_str "1RB1RE_1RC0RA_0LD---_1RB0LE_1RD1LF_1LA1LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27770907). vm_cast_no_check (eq_refl (Some true)). Qed.
