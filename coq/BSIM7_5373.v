(* BSIM7_5373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2788928898518 ops=22609893 p=10 *)
Lemma bsim_5373_00 : halts (TM_from_str "1RB0RF_0LC0LE_1LA1LD_1LB1RG_0LD1RF_0RA0LE_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22609909). vm_cast_no_check (eq_refl (Some true)). Qed.
