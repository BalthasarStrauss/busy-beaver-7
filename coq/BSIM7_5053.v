(* BSIM7_5053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97988968641052 ops=32827742 p=12 *)
Lemma bsim_5053_00 : halts (TM_from_str "1RB0LG_0LC0RE_0LA1LD_1LA0LF_1RB1RE_1LC---_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32827758). vm_cast_no_check (eq_refl (Some true)). Qed.
