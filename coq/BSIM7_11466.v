(* BSIM7_11466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217300148055929 ops=47471700 p=12 *)
Lemma bsim_11466_00 : halts (TM_from_str "1RB0LA_0RC0RE_1LC0LD_1RA1RG_1LC0RF_1RE1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47471716). vm_cast_no_check (eq_refl (Some true)). Qed.
