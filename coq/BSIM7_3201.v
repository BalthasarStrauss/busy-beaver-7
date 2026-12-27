(* BSIM7_3201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113205926427868 ops=24360995 p=12 *)
Lemma bsim_3201_00 : halts (TM_from_str "1RB1RC_1LC0LE_1RF1LD_1LA1LG_0LA1LB_0RE0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24361011). vm_cast_no_check (eq_refl (Some true)). Qed.
