(* BSIM7_12853.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67303123773648 ops=30327038 p=12 *)
Lemma bsim_12853_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_0LB0LE_1RB0RE_0LA0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30327054). vm_cast_no_check (eq_refl (Some true)). Qed.
