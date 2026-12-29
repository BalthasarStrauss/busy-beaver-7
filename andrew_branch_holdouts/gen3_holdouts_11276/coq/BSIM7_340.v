(* BSIM7_340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148644423016 ops=2166841 p=12 *)
Lemma bsim_340_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2166857). vm_cast_no_check (eq_refl (Some true)). Qed.
