(* BSIM7_5821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34280007054 ops=32620554 p=12 *)
Lemma bsim_5821_00 : halts (TM_from_str "1RB0LE_1LC1RB_1RG0LD_1RE1LF_1LA0LG_0LB1LD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32620570). vm_cast_no_check (eq_refl (Some true)). Qed.
