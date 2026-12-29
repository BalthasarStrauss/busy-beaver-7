(* BSIM7_3547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11900665604236 ops=31077250 p=12 *)
Lemma bsim_3547_00 : halts (TM_from_str "1RB---_1RC1RA_1LD0LC_1RE0LC_0RF0LF_1RC0RG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31077266). vm_cast_no_check (eq_refl (Some true)). Qed.
