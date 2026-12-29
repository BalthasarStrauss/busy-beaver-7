(* BSIM7_14696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40144079546666 ops=24383771 p=12 *)
Lemma bsim_14696_00 : halts (TM_from_str "1RB1RG_0RC1RA_1RD0LA_1RE0RB_1LF1RB_1LB0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24383787). vm_cast_no_check (eq_refl (Some true)). Qed.
