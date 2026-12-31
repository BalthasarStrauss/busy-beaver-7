(* BSIM7_15857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24181026332271 ops=21957578 p=12 *)
Lemma bsim_15857_00 : halts (TM_from_str "1RB1RG_0RC1RG_1RD0LA_0RE1RB_1RF1LG_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21957594). vm_cast_no_check (eq_refl (Some true)). Qed.
