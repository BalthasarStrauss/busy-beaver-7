(* BSIM7_14002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26755080741 ops=23344841 p=12 *)
Lemma bsim_14002_00 : halts (TM_from_str "1RB1LC_0RC1RA_0LD0LE_1LA0LG_1LC1RF_0RE0RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23344857). vm_cast_no_check (eq_refl (Some true)). Qed.
