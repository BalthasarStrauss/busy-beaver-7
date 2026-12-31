(* BSIM7_17051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45928614690411 ops=20230673 p=12 *)
Lemma bsim_17051_00 : halts (TM_from_str "1RB---_0LC1RE_1RA0LD_0RE1LG_1LB1RF_0RE1RA_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20230689). vm_cast_no_check (eq_refl (Some true)). Qed.
