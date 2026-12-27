(* BSIM7_5185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5006157672497 ops=32697258 p=8 *)
Lemma bsim_5185_00 : halts (TM_from_str "1RB0LE_0RC0RA_0LD1RF_1LA0LB_1LD1LG_0RB1LB_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32697274). vm_cast_no_check (eq_refl (Some true)). Qed.
