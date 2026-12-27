(* BSIM7_6688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70100952541 ops=24046765 p=12 *)
Lemma bsim_6688_00 : halts (TM_from_str "1RB1LA_0RC0RG_1LD0LA_1LE0LC_1LB0RF_0LC1RE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24046781). vm_cast_no_check (eq_refl (Some true)). Qed.
