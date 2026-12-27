(* BSIM7_4823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45041913779061 ops=29409754 p=12 *)
Lemma bsim_4823_00 : halts (TM_from_str "1RB0RF_1RC0LG_0LD1RD_---1RE_0LA0RE_1LF1LB_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29409770). vm_cast_no_check (eq_refl (Some true)). Qed.
