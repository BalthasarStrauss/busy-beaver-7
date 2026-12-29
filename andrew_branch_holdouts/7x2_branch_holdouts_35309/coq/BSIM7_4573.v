(* BSIM7_4573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046254 ops=54157941 p=12 *)
Lemma bsim_4573_00 : halts (TM_from_str "1RB---_1LC0LE_1LB1RD_0LA0RE_1RF1LE_1RC0RG_0LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54157957). vm_cast_no_check (eq_refl (Some true)). Qed.
