(* BSIM7_16147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130653104567037 ops=20447732 p=12 *)
Lemma bsim_16147_00 : halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_---0LA_1LB1LA_1LA0RG_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20447748). vm_cast_no_check (eq_refl (Some true)). Qed.
