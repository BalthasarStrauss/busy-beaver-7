(* BSIM7_6571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1430300526120969 ops=121136545 p=12 *)
Lemma bsim_6571_00 : halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_0RE1RF_0LF0LC_1RA---_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 121136561). vm_cast_no_check (eq_refl (Some true)). Qed.
