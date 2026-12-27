(* BSIM7_3189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119284683329 ops=22602318 p=8 *)
Lemma bsim_3189_00 : halts (TM_from_str "1RB0RC_0RC0LE_1RD1RG_1LE0LB_1RA0LF_1LD1LE_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22602334). vm_cast_no_check (eq_refl (Some true)). Qed.
