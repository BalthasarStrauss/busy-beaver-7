(* BSIM7_1981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115794289179 ops=28668173 p=12 *)
Lemma bsim_1981_00 : halts (TM_from_str "1RB0RB_0LC0LA_1LE1LD_1LC1RG_1RF0RD_---1RE_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28668189). vm_cast_no_check (eq_refl (Some true)). Qed.
