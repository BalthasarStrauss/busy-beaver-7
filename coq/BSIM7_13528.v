(* BSIM7_13528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46096779035 ops=25466361 p=12 *)
Lemma bsim_13528_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD0LE_0LC0LG_1RA0LF_1RA1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25466377). vm_cast_no_check (eq_refl (Some true)). Qed.
