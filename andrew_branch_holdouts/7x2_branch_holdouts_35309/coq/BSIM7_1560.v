(* BSIM7_1560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110610078625 ops=3009126 p=9 *)
Lemma bsim_1560_00 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_1LC1RB_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 3009142). vm_cast_no_check (eq_refl (Some true)). Qed.
