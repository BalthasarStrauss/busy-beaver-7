(* BSIM7_5154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=331928788289 ops=82069261 p=6 *)
Lemma bsim_5154_00 : halts (TM_from_str "1RB1LE_0LC---_1RE1LD_1LC0LA_0LF0RE_0RC1LG_0LD1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 82069277). vm_cast_no_check (eq_refl (Some true)). Qed.
