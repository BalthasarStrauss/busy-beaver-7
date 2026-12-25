(* BSIM7_486.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 486) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=340460876400032 ops=83781282 p=10 *)
Lemma bsim_486_00 : halts (TM_from_str "1RB---_1LC0LA_1RD0LC_1LE0RF_0LB1LD_0RF1RG_1RE0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 83781298). vm_cast_no_check (eq_refl (Some true)). Qed.
