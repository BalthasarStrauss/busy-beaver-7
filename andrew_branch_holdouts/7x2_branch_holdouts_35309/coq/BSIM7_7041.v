(* BSIM7_7041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21472302165 ops=252336445 p=12 *)
Lemma bsim_7041_00 : halts (TM_from_str "1RB1LF_1LC0LA_1RD1LB_0LC0RE_0RC0RA_1RG0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 252336461). vm_cast_no_check (eq_refl (Some true)). Qed.
