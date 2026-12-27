(* BSIM7_11417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144784733518807 ops=47304000 p=12 *)
Lemma bsim_11417_00 : halts (TM_from_str "1RB0LG_0RC0RB_0LD1LF_1LE1LA_0LA1LC_1RA---_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47304016). vm_cast_no_check (eq_refl (Some true)). Qed.
