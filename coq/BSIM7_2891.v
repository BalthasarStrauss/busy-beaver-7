(* BSIM7_2891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35282511556348 ops=36155925 p=12 *)
Lemma bsim_2891_00 : halts (TM_from_str "1RB1LF_0RC---_1LD0LC_1RE1LG_0RF1RE_1LB0RE_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36155941). vm_cast_no_check (eq_refl (Some true)). Qed.
