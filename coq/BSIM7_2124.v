(* BSIM7_2124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25376279965990 ops=30147064 p=12 *)
Lemma bsim_2124_00 : halts (TM_from_str "1RB1LA_1RC0LF_0RD1RF_1RE1LD_1LA0RG_---0LA_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30147080). vm_cast_no_check (eq_refl (Some true)). Qed.
