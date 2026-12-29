(* BSIM7_11776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34910148037687 ops=21934248 p=8 *)
Lemma bsim_11776_00 : halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1LA0LA_1RB0RF_1RG1LB_1RE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21934264). vm_cast_no_check (eq_refl (Some true)). Qed.
