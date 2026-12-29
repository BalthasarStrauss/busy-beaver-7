(* BSIM7_5127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=461578342424570 ops=78822120 p=12 *)
Lemma bsim_5127_00 : halts (TM_from_str "1RB1RC_1LC0LG_0RA1RD_1RG1RE_1LF0LA_1LC0LF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78822136). vm_cast_no_check (eq_refl (Some true)). Qed.
