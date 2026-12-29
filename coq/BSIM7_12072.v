(* BSIM7_12072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85830989061872 ops=37128463 p=12 *)
Lemma bsim_12072_00 : halts (TM_from_str "1RB0LC_1RC1RE_1LD1LA_1RD1LC_1LE0RF_---1RG_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37128479). vm_cast_no_check (eq_refl (Some true)). Qed.
