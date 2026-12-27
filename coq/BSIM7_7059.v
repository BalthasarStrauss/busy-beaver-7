(* BSIM7_7059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106391917932 ops=36313522 p=10 *)
Lemma bsim_7059_00 : halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE0LA_1LF1RE_1RB0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313538). vm_cast_no_check (eq_refl (Some true)). Qed.
