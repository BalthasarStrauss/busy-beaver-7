(* BSIM7_18331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61581548380 ops=22831971 p=12 *)
Lemma bsim_18331_00 : halts (TM_from_str "1RB1RC_1LC1RG_1LD0LB_1RE1LC_1RG1RF_---1RE_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22831987). vm_cast_no_check (eq_refl (Some true)). Qed.
