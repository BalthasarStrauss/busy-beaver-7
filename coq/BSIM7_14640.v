(* BSIM7_14640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59840628293836 ops=25614200 p=7 *)
Lemma bsim_14640_00 : halts (TM_from_str "1RB---_1RC0LF_0LD1LA_0RF1LE_1RG0LC_1LG0RG_0LB0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25614216). vm_cast_no_check (eq_refl (Some true)). Qed.
