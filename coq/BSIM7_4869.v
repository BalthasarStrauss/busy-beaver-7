(* BSIM7_4869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30892966394460 ops=20965274 p=12 *)
Lemma bsim_4869_00 : halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_1LA0RF_1RD0LE_0RB0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20965290). vm_cast_no_check (eq_refl (Some true)). Qed.
