(* BSIM7_7847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41522278294026 ops=32432613 p=12 *)
Lemma bsim_7847_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_1LG---_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32432629). vm_cast_no_check (eq_refl (Some true)). Qed.
