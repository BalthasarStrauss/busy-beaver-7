(* BSIM7_7048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2184003467317 ops=34936988 p=8 *)
Lemma bsim_7048_00 : halts (TM_from_str "1RB1RE_0RC---_1RD0LE_0RE1LA_1LF0RC_0LA0LG_1LC1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34937004). vm_cast_no_check (eq_refl (Some true)). Qed.
