(* BSIM7_6314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138538789117151 ops=29352118 p=12 *)
Lemma bsim_6314_00 : halts (TM_from_str "1RB0LC_1LC1RF_1LE1LD_1LB1LA_0RF0RE_1RG1RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29352134). vm_cast_no_check (eq_refl (Some true)). Qed.
