(* BSIM7_15450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31697762267796 ops=20017350 p=12 *)
Lemma bsim_15450_00 : halts (TM_from_str "1RB---_1LC0LF_1RF1LD_1LE0RG_0LC1LA_1LB0RD_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20017366). vm_cast_no_check (eq_refl (Some true)). Qed.
