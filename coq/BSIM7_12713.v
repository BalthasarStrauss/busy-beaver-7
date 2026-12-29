(* BSIM7_12713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74680301725 ops=32413174 p=12 *)
Lemma bsim_12713_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LD0LA_0LA0LA_1RF0RG_---0RB_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413190). vm_cast_no_check (eq_refl (Some true)). Qed.
