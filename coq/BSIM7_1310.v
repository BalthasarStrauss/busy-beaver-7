(* BSIM7_1310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15696972044865 ops=22024947 p=12 *)
Lemma bsim_1310_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE0RG_0LA1LC_0RE---_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22024963). vm_cast_no_check (eq_refl (Some true)). Qed.
