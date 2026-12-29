(* BSIM7_13229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57708982860514 ops=35666304 p=12 *)
Lemma bsim_13229_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RA0RD_---1LE_1LF0LE_0RG1LE_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666320). vm_cast_no_check (eq_refl (Some true)). Qed.
