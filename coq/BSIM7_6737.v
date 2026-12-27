(* BSIM7_6737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36208956429561 ops=30266786 p=12 *)
Lemma bsim_6737_00 : halts (TM_from_str "1RB1LG_1LC1LB_1LD0LB_1LE---_1RF1RE_1LA0RE_1LG0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30266802). vm_cast_no_check (eq_refl (Some true)). Qed.
