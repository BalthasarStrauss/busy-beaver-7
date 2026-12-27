(* BSIM7_10991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254158567252323 ops=46496666 p=12 *)
Lemma bsim_10991_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LF1LA_0RA0RC_1LA1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46496682). vm_cast_no_check (eq_refl (Some true)). Qed.
