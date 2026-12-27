(* BSIM7_5727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33057595595 ops=21483475 p=12 *)
Lemma bsim_5727_00 : halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LD1RE_1RG1RC_1LA1LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21483491). vm_cast_no_check (eq_refl (Some true)). Qed.
