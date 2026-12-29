(* BSIM7_13470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305176960112084 ops=42199267 p=12 *)
Lemma bsim_13470_00 : halts (TM_from_str "1RB1LA_1LC0RB_1LE0LD_0RC---_1LF1LE_0LG1LA_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42199283). vm_cast_no_check (eq_refl (Some true)). Qed.
