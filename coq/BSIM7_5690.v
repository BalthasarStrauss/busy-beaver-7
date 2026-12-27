(* BSIM7_5690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73789853731624 ops=36061738 p=12 *)
Lemma bsim_5690_00 : halts (TM_from_str "1RB1LB_1LC0RF_1RF1LD_1LE0LA_0LB1LG_0RG1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36061754). vm_cast_no_check (eq_refl (Some true)). Qed.
