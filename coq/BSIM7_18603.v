(* BSIM7_18603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35704218828578 ops=23801474 p=12 *)
Lemma bsim_18603_00 : halts (TM_from_str "1RB1LC_0LA0RF_1LD0LF_0LE1LG_1LA0RG_1RB0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23801490). vm_cast_no_check (eq_refl (Some true)). Qed.
