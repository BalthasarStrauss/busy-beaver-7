(* BSIM7_8049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=29204584767 ops=29292394 p=8 *)
Lemma bsim_8049_00 : ~ halts (TM_from_str "1RB1RA_1RC1RG_1LD0LF_1RE0LE_---0LC_1RG1LF_1LF0RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 29292410). vm_cast_no_check (eq_refl (Some false)). Qed.
