(* BSIM7_13200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40783309062555 ops=30921275 p=8 *)
Lemma bsim_13200_00 : halts (TM_from_str "1RB1RG_1RC0LC_1LB1LD_0LE0RA_1RF0LC_1RD0RG_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30921291). vm_cast_no_check (eq_refl (Some true)). Qed.
