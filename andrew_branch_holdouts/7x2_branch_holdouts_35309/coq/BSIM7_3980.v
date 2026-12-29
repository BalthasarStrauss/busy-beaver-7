(* BSIM7_3980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92083445758164 ops=36889556 p=12 *)
Lemma bsim_3980_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_0LF1LC_0RD0RE_1RB1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36889572). vm_cast_no_check (eq_refl (Some true)). Qed.
