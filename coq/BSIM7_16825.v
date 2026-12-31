(* BSIM7_16825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23304044165363 ops=23058731 p=8 *)
Lemma bsim_16825_00 : halts (TM_from_str "1RB1LF_1RC---_1RD1LE_1LE0RG_1LF1LA_1LC0LA_0RD1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058747). vm_cast_no_check (eq_refl (Some true)). Qed.
