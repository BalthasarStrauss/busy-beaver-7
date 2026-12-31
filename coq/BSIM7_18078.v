(* BSIM7_18078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64853893877 ops=21108471 p=12 *)
Lemma bsim_18078_00 : halts (TM_from_str "1RB1RE_1LB0LC_1RD1LC_1LA1RF_0RG0RB_0RA0LD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108487). vm_cast_no_check (eq_refl (Some true)). Qed.
