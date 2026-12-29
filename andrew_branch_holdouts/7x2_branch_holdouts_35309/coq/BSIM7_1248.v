(* BSIM7_1248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294127630556 ops=2330394 p=12 *)
Lemma bsim_1248_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB0RG_0RA0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330410). vm_cast_no_check (eq_refl (Some true)). Qed.
