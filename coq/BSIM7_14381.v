(* BSIM7_14381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71826140956 ops=24963879 p=12 *)
Lemma bsim_14381_00 : halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1LE1RG_1LF1RF_1LG0LB_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24963895). vm_cast_no_check (eq_refl (Some true)). Qed.
