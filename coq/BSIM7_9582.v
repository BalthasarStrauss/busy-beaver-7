(* BSIM7_9582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47170466456707 ops=21805225 p=10 *)
Lemma bsim_9582_00 : halts (TM_from_str "1RB0RE_1LC1RG_0RE0LD_1LC1LD_---1RF_0RG0RC_1RB1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21805241). vm_cast_no_check (eq_refl (Some true)). Qed.
