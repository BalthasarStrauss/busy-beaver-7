(* BSIM7_16977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58589860552503 ops=20455707 p=12 *)
Lemma bsim_16977_00 : halts (TM_from_str "1RB0LE_0RC1LD_1LD1RF_0LA1LB_1LD0LG_1LA0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20455723). vm_cast_no_check (eq_refl (Some true)). Qed.
