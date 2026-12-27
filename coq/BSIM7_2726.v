(* BSIM7_2726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27347765633234 ops=26894085 p=12 *)
Lemma bsim_2726_00 : halts (TM_from_str "1RB0RG_0RC0RG_1RD1RA_0RE0RC_1RF---_1LG1LF_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26894101). vm_cast_no_check (eq_refl (Some true)). Qed.
