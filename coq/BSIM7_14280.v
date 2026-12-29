(* BSIM7_14280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44664377938079 ops=24822889 p=12 *)
Lemma bsim_14280_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0RE1LE_0LG1LB_1LB0RB_0LG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24822905). vm_cast_no_check (eq_refl (Some true)). Qed.
