(* BSIM7_5036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52093330417917 ops=29953246 p=12 *)
Lemma bsim_5036_00 : halts (TM_from_str "1RB1LE_1LB1LC_1RD0RE_1RA1RB_1RF0LE_0LA1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29953262). vm_cast_no_check (eq_refl (Some true)). Qed.
