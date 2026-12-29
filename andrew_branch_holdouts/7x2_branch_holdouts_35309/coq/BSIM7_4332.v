(* BSIM7_4332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724199965 ops=48019554 p=12 *)
Lemma bsim_4332_00 : halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1RE1LC_1RA1RF_1RA1LG_0RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
