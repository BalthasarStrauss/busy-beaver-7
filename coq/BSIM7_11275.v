(* BSIM7_11275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=384312334059947 ops=46813547 p=12 *)
Lemma bsim_11275_00 : halts (TM_from_str "1RB0LB_1LC0RD_0RD1LA_1LG0RE_1RF---_0RG0LC_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46813563). vm_cast_no_check (eq_refl (Some true)). Qed.
