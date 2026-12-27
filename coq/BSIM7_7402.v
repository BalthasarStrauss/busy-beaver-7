(* BSIM7_7402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104456618159643 ops=21292680 p=12 *)
Lemma bsim_7402_00 : halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1RE0RA_1LD1RG_1LB0LA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21292696). vm_cast_no_check (eq_refl (Some true)). Qed.
