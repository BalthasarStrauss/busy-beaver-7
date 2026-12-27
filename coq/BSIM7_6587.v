(* BSIM7_6587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95607077773821 ops=34113024 p=7 *)
Lemma bsim_6587_00 : halts (TM_from_str "1RB0RC_0LA1RC_1RD0LC_1LE0RF_1LF1LB_0RB0RG_0LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
