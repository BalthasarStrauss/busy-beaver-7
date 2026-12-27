(* BSIM7_6432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71252972685 ops=26729330 p=6 *)
Lemma bsim_6432_00 : halts (TM_from_str "1RB1RA_1LC1RG_1LE0LD_1LC0RF_1RD0RA_1LB1RF_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26729346). vm_cast_no_check (eq_refl (Some true)). Qed.
