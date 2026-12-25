(* BSIM7_1040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222383882190 ops=85055104 p=12 *)
Lemma bsim_1040_00 : halts (TM_from_str "1RB1LA_1LC0RD_---0LD_1LE1RD_1LF0LA_0RD0LG_0RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85055120). vm_cast_no_check (eq_refl (Some true)). Qed.
