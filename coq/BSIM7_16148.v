(* BSIM7_16148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217340031995 ops=20462777 p=12 *)
Lemma bsim_16148_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_1RB1RE_0RB0RF_1RG1LE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.
