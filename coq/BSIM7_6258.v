(* BSIM7_6258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20596927065808 ops=20368340 p=12 *)
Lemma bsim_6258_00 : halts (TM_from_str "1RB1LE_0RC0RB_0LD0RG_1LE---_0LF1LA_0LA1LC_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20368356). vm_cast_no_check (eq_refl (Some true)). Qed.
