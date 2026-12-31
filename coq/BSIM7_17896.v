(* BSIM7_17896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57755929066752 ops=20475252 p=12 *)
Lemma bsim_17896_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_1LG0RE_1LC1LF_1RD---_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20475268). vm_cast_no_check (eq_refl (Some true)). Qed.
