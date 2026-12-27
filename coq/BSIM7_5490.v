(* BSIM7_5490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20217028770330 ops=34945634 p=12 *)
Lemma bsim_5490_00 : halts (TM_from_str "1RB1RE_1LC0LA_1LA1LD_1LC1LF_0RA1RA_---1LG_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34945650). vm_cast_no_check (eq_refl (Some true)). Qed.
