(* BSIM7_1202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294124660111 ops=2330380 p=12 *)
Lemma bsim_1202_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
