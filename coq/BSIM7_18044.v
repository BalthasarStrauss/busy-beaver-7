(* BSIM7_18044.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18044) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90426574487017 ops=20469858 p=12 *)
Lemma bsim_18044_00 : halts (TM_from_str "1RB1RE_1LC1RC_1RF1LD_1RA0LG_---1RC_1RA0RF_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20469874). vm_cast_no_check (eq_refl (Some true)). Qed.
