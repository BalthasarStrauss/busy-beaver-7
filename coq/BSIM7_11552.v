(* BSIM7_11552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50046544231009 ops=29409754 p=12 *)
Lemma bsim_11552_00 : halts (TM_from_str "1RB0LF_0RC1RE_1LC1LD_1RB0LG_---1RF_0LA0RF_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29409770). vm_cast_no_check (eq_refl (Some true)). Qed.
