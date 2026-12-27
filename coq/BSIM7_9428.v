(* BSIM7_9428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134640464110652 ops=42372290 p=12 *)
Lemma bsim_9428_00 : halts (TM_from_str "1RB1LC_0RC0RE_0LD0RB_1RC1LA_0LF1LG_1RB1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42372306). vm_cast_no_check (eq_refl (Some true)). Qed.
