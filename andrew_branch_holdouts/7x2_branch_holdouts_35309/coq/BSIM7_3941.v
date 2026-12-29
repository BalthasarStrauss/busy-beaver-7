(* BSIM7_3941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84050921010478 ops=36179579 p=12 *)
Lemma bsim_3941_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1LF0LC_1RE0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36179595). vm_cast_no_check (eq_refl (Some true)). Qed.
