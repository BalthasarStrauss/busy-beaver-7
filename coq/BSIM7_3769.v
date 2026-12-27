(* BSIM7_3769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37008034720 ops=20070543 p=12 *)
Lemma bsim_3769_00 : halts (TM_from_str "1RB0RE_1RC1RF_0LD1RA_1LF1LC_1RD1LC_0RG1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20070559). vm_cast_no_check (eq_refl (Some true)). Qed.
