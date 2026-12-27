(* BSIM7_8647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502496348259 ops=38585482 p=12 *)
Lemma bsim_8647_00 : halts (TM_from_str "1RB1RA_1LC0RG_1LE1RD_1RA0RB_1RF0LB_---1RD_0RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38585498). vm_cast_no_check (eq_refl (Some true)). Qed.
