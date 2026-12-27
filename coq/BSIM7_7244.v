(* BSIM7_7244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29320336637625 ops=23593278 p=12 *)
Lemma bsim_7244_00 : halts (TM_from_str "1RB1LE_0RC0LA_1LC0LD_1RA1LF_1RD0RE_0LG0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23593294). vm_cast_no_check (eq_refl (Some true)). Qed.
