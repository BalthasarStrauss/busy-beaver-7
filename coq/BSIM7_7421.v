(* BSIM7_7421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32151307326 ops=21550919 p=8 *)
Lemma bsim_7421_00 : halts (TM_from_str "1RB1LF_0LC1LC_1RF1LD_1LE0LB_0RB---_0LA0RG_0RC0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21550935). vm_cast_no_check (eq_refl (Some true)). Qed.
