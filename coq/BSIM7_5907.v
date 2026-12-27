(* BSIM7_5907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193004909334831 ops=37046506 p=12 *)
Lemma bsim_5907_00 : halts (TM_from_str "1RB0RC_0LC1LF_---0RD_1RE1LE_0LB1RG_1LA1LD_0LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046522). vm_cast_no_check (eq_refl (Some true)). Qed.
