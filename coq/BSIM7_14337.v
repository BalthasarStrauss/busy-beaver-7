(* BSIM7_14337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913874418457 ops=22307804 p=12 *)
Lemma bsim_14337_00 : halts (TM_from_str "1RB1LD_1RC0LG_1LA0RF_0LA1RE_0LB0LA_0RD1RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307820). vm_cast_no_check (eq_refl (Some true)). Qed.
