(* BSIM7_17263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495590043701 ops=24160895 p=12 *)
Lemma bsim_17263_00 : halts (TM_from_str "1RB1LG_1RC1RB_1LD0RE_0LA1LC_1LF0LC_0RB---_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24160911). vm_cast_no_check (eq_refl (Some true)). Qed.
