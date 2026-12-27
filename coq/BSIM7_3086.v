(* BSIM7_3086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53737575748455 ops=36946737 p=8 *)
Lemma bsim_3086_00 : halts (TM_from_str "1RB0RE_1LC0RG_---0LD_1LE0LF_1RA1RB_1LD1LB_1RE0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36946753). vm_cast_no_check (eq_refl (Some true)). Qed.
