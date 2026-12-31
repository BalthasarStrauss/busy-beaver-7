(* BSIM7_17129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150720 ops=21079904 p=12 *)
Lemma bsim_17129_00 : halts (TM_from_str "1RB0LD_1LC0RF_1LG1RD_1RE1LD_1LG0RB_1LF1LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21079920). vm_cast_no_check (eq_refl (Some true)). Qed.
