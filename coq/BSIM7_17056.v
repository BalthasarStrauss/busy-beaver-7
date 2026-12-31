(* BSIM7_17056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259458 ops=20805991 p=12 *)
Lemma bsim_17056_00 : halts (TM_from_str "1RB0LE_1LC1RD_0RD0LB_1LD0RE_1LA1RF_0RA1RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20806007). vm_cast_no_check (eq_refl (Some true)). Qed.
