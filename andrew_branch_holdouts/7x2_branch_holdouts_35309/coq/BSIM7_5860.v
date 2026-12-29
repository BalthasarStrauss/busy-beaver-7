(* BSIM7_5860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824196 ops=88783930 p=9 *)
Lemma bsim_5860_00 : halts (TM_from_str "1RB1LD_1LC0RG_0LF1RD_1LE1LD_1RF0LA_---0RB_1LE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
