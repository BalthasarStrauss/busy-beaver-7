(* BSIM7_16488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26055806659359 ops=22012881 p=12 *)
Lemma bsim_16488_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_0RF0RE_1LD1LC_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012897). vm_cast_no_check (eq_refl (Some true)). Qed.
