(* BSIM7_2561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3683701549702 ops=23912814 p=12 *)
Lemma bsim_2561_00 : halts (TM_from_str "1RB0RA_0RC0LE_1LD0RE_1LB---_1LA1LF_1LG0LC_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23912830). vm_cast_no_check (eq_refl (Some true)). Qed.
