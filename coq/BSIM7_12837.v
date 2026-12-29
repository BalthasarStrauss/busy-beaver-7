(* BSIM7_12837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2933430437863 ops=28513342 p=12 *)
Lemma bsim_12837_00 : halts (TM_from_str "1RB0LD_1RC0RB_1RD1RF_1LE0LD_0RE1LA_---0RG_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28513358). vm_cast_no_check (eq_refl (Some true)). Qed.
