(* BSIM7_9776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179123792644 ops=42846815 p=6 *)
Lemma bsim_9776_00 : halts (TM_from_str "1RB1LD_1LC0RF_1RB0RD_0LG1LE_1LB---_0LA0RG_1LA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42846831). vm_cast_no_check (eq_refl (Some true)). Qed.
