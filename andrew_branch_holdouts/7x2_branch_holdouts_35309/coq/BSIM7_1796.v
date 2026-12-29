(* BSIM7_1796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10365683572 ops=5821493 p=6 *)
Lemma bsim_1796_00 : halts (TM_from_str "1RB---_0LC0RB_1LG1LD_1LE1LC_0LF0LE_1RC0RA_1RF1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 5821509). vm_cast_no_check (eq_refl (Some true)). Qed.
