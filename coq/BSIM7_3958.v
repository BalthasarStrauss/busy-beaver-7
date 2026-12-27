(* BSIM7_3958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21059073822662 ops=27008099 p=12 *)
Lemma bsim_3958_00 : halts (TM_from_str "1RB---_1RC0RA_0RD1RD_1RE0RF_1LF1LC_1RB0LG_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27008115). vm_cast_no_check (eq_refl (Some true)). Qed.
