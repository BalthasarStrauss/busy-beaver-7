(* BSIM7_9672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2317281681184 ops=31514393 p=12 *)
Lemma bsim_9672_00 : halts (TM_from_str "1RB0LC_0LC1RC_0RE1RD_1RC0RC_1LF0RB_0LG---_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31514409). vm_cast_no_check (eq_refl (Some true)). Qed.
