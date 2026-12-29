(* BSIM7_4606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046256 ops=54157991 p=12 *)
Lemma bsim_4606_00 : halts (TM_from_str "1RB1LD_1LC0RE_---1RA_1LB0LE_1LF1RE_1LA0LG_0RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158007). vm_cast_no_check (eq_refl (Some true)). Qed.
