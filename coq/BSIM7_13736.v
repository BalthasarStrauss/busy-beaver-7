(* BSIM7_13736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5248250653412 ops=21299087 p=12 *)
Lemma bsim_13736_00 : halts (TM_from_str "1RB1LD_1LC0RA_0LF1RD_0RB0LE_0LG1LB_1LA0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299103). vm_cast_no_check (eq_refl (Some true)). Qed.
