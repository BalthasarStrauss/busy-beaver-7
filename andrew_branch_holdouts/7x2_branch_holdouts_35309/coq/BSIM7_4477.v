(* BSIM7_4477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734357524 ops=54137360 p=12 *)
Lemma bsim_4477_00 : halts (TM_from_str "1RB1LA_1RC0RD_0LD1RG_1LE1RE_1LF1RE_---0LA_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
