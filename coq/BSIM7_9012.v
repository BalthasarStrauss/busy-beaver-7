(* BSIM7_9012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68511390226100 ops=41351521 p=12 *)
Lemma bsim_9012_00 : halts (TM_from_str "1RB0LF_1LC1RD_1LC1LA_---0RE_0RB0RE_1LG1LF_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41351537). vm_cast_no_check (eq_refl (Some true)). Qed.
