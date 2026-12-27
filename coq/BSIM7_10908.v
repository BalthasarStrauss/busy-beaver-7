(* BSIM7_10908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6206302205761 ops=45956564 p=8 *)
Lemma bsim_10908_00 : halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_1RE0LG_1RB0RE_0LA1LA_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45956580). vm_cast_no_check (eq_refl (Some true)). Qed.
