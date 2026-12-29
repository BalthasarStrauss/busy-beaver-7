(* BSIM7_14557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39712492443615 ops=25364340 p=7 *)
Lemma bsim_14557_00 : halts (TM_from_str "1RB1RE_0LC0RC_1LE1LD_1RA0LD_0RF---_1RG1RF_1LD0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25364356). vm_cast_no_check (eq_refl (Some true)). Qed.
