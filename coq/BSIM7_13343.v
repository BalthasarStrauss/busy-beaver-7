(* BSIM7_13343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38125819074385 ops=24712703 p=12 *)
Lemma bsim_13343_00 : halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1RE0LA_1RF0RB_1LG1RA_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24712719). vm_cast_no_check (eq_refl (Some true)). Qed.
