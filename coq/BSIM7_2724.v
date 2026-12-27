(* BSIM7_2724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135154301623783 ops=26805541 p=12 *)
Lemma bsim_2724_00 : halts (TM_from_str "1RB---_1LC1RD_1LA0RC_1LE0LG_1RC0LF_0LC0LD_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26805557). vm_cast_no_check (eq_refl (Some true)). Qed.
