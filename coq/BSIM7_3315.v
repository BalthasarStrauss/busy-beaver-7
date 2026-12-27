(* BSIM7_3315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2869403829186 ops=35774107 p=8 *)
Lemma bsim_3315_00 : halts (TM_from_str "1RB1RE_1LC0LD_1LE0LD_1RC0RG_0LF0LB_0RA1RD_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35774123). vm_cast_no_check (eq_refl (Some true)). Qed.
