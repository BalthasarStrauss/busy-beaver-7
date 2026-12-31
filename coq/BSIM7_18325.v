(* BSIM7_18325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28731155433039 ops=22774820 p=7 *)
Lemma bsim_18325_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD0RB_0RA0LE_0LF1RC_1RD0LD_---1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22774836). vm_cast_no_check (eq_refl (Some true)). Qed.
