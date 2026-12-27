(* BSIM7_6133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1257727324022 ops=26302698 p=4 *)
Lemma bsim_6133_00 : halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_0LG1LE_0LC1RB_---0LA_0RE1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26302714). vm_cast_no_check (eq_refl (Some true)). Qed.
