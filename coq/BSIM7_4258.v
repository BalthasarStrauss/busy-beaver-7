(* BSIM7_4258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8095779019702 ops=34033084 p=8 *)
Lemma bsim_4258_00 : halts (TM_from_str "1RB0LD_1RC0LE_1RD0RF_1LE---_1LB1LE_1RF0RG_0RA1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34033100). vm_cast_no_check (eq_refl (Some true)). Qed.
