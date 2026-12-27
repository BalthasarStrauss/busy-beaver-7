(* BSIM7_2680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15696966257951 ops=22024947 p=12 *)
Lemma bsim_2680_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE0LG_0LA1LC_0RE---_1LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22024963). vm_cast_no_check (eq_refl (Some true)). Qed.
