(* BSIM7_8512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84305476078421 ops=40236826 p=8 *)
Lemma bsim_8512_00 : halts (TM_from_str "1RB0LF_1LB0LC_1LD1RE_1LA0RF_0RA1RD_1LG0LE_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40236842). vm_cast_no_check (eq_refl (Some true)). Qed.
