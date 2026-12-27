(* BSIM7_8872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31750884633592 ops=40857780 p=6 *)
Lemma bsim_8872_00 : halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0LC1LC_1RC1RF_1RG0RF_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40857796). vm_cast_no_check (eq_refl (Some true)). Qed.
