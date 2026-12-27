(* BSIM7_10220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198118438341584 ops=43806774 p=12 *)
Lemma bsim_10220_00 : halts (TM_from_str "1RB---_1LC1RG_0LF1LD_1LE0RB_0RE0LC_1LA1RB_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43806790). vm_cast_no_check (eq_refl (Some true)). Qed.
