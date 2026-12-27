(* BSIM7_8127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137098764126 ops=36152159 p=12 *)
Lemma bsim_8127_00 : halts (TM_from_str "1RB1LD_1LC0RC_1RD0RD_1LA0LE_1LB1RF_1RE1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36152175). vm_cast_no_check (eq_refl (Some true)). Qed.
