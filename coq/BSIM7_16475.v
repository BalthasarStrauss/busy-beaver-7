(* BSIM7_16475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52354705637 ops=21818200 p=12 *)
Lemma bsim_16475_00 : halts (TM_from_str "1RB0LF_0RC1RC_1LD0RB_1LE0LB_1LA1RE_0LG1LD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21818216). vm_cast_no_check (eq_refl (Some true)). Qed.
