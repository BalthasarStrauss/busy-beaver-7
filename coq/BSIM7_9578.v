(* BSIM7_9578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23236219204334 ops=21048555 p=12 *)
Lemma bsim_9578_00 : halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_1LB0LF_1RB0RE_1LA0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21048571). vm_cast_no_check (eq_refl (Some true)). Qed.
