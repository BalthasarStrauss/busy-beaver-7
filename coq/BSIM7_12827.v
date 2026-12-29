(* BSIM7_12827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74042194381 ops=26729330 p=6 *)
Lemma bsim_12827_00 : halts (TM_from_str "1RB0RG_1LC0RD_1LA0LB_1LE1RD_1LC0RF_---1LA_1RE1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26729346). vm_cast_no_check (eq_refl (Some true)). Qed.
