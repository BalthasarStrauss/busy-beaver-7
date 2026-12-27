(* BSIM7_8271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8368048168866 ops=38830853 p=12 *)
Lemma bsim_8271_00 : halts (TM_from_str "1RB1LA_1RC0LF_1RD0RD_0RE0RG_1LE1RF_---0LA_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38830869). vm_cast_no_check (eq_refl (Some true)). Qed.
