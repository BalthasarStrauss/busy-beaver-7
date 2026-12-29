(* BSIM7_12939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=242101534043507 ops=41671961 p=9 *)
Lemma bsim_12939_00 : halts (TM_from_str "1RB0RG_1LC1LD_0LD0LC_1LE1RA_0LF1LB_0RA---_0RE1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41671977). vm_cast_no_check (eq_refl (Some true)). Qed.
