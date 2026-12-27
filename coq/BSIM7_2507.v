(* BSIM7_2507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46502075867943 ops=34472557 p=12 *)
Lemma bsim_2507_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LA0LD_1RC1LG_0RB0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34472573). vm_cast_no_check (eq_refl (Some true)). Qed.
