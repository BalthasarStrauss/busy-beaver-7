(* BSIM7_9925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101037696463547 ops=43355621 p=12 *)
Lemma bsim_9925_00 : halts (TM_from_str "1RB1LF_0LC0LG_1RE1RD_0RC0RD_0LA1LE_1RE0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355637). vm_cast_no_check (eq_refl (Some true)). Qed.
