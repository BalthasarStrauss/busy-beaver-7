(* BSIM7_16771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82405733051997 ops=23019941 p=12 *)
Lemma bsim_16771_00 : halts (TM_from_str "1RB1LB_1LA1RC_1LE0LD_---0LB_1LB1LF_0RG0LC_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23019957). vm_cast_no_check (eq_refl (Some true)). Qed.
