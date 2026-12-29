(* BSIM7_11877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61380280067603 ops=31436737 p=4 *)
Lemma bsim_11877_00 : halts (TM_from_str "1RB0RA_1LC0LD_1LG0RD_0LF1LE_1RF1RA_1LB0RE_0RC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31436753). vm_cast_no_check (eq_refl (Some true)). Qed.
