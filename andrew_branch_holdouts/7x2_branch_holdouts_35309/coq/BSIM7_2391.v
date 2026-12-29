(* BSIM7_2391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44074611684 ops=15389912 p=8 *)
Lemma bsim_2391_00 : halts (TM_from_str "1RB0LE_0LC0RE_1LA0LD_1LC0LF_0RF0RA_0LG0RB_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 15389928). vm_cast_no_check (eq_refl (Some true)). Qed.
