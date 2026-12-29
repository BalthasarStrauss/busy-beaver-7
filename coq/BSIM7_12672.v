(* BSIM7_12672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40683358145931 ops=27317315 p=12 *)
Lemma bsim_12672_00 : halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LB1LE_0LA1RE_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27317331). vm_cast_no_check (eq_refl (Some true)). Qed.
