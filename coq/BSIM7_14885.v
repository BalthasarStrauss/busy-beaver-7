(* BSIM7_14885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57310833141917 ops=24931179 p=12 *)
Lemma bsim_14885_00 : halts (TM_from_str "1RB0LD_0RC0RB_0RD0LE_1RE1LF_1LA1LE_1LG0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24931195). vm_cast_no_check (eq_refl (Some true)). Qed.
