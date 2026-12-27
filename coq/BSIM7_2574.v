(* BSIM7_2574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63775412182 ops=25902660 p=12 *)
Lemma bsim_2574_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD0RE_0LA1LD_1RG1RB_1RB0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25902676). vm_cast_no_check (eq_refl (Some true)). Qed.
