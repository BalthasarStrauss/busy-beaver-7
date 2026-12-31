(* BSIM7_15655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17592341281346 ops=27071849 p=11 *)
Lemma bsim_15655_00 : halts (TM_from_str "1RB0RD_1RC0RG_0RD---_1LE1LA_1LF1LE_1RD0LF_1LC1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 27071865). vm_cast_no_check (eq_refl (Some true)). Qed.
