(* BSIM7_15832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8425419633186 ops=27569267 p=12 *)
Lemma bsim_15832_00 : halts (TM_from_str "1RB1LD_1RC1RF_0LD1LC_1RE0LA_0RB1RD_1RB0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27569283). vm_cast_no_check (eq_refl (Some true)). Qed.
