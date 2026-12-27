(* BSIM7_2369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157016824958173 ops=32905695 p=10 *)
Lemma bsim_2369_00 : halts (TM_from_str "1RB---_0RC0LD_1LD0RF_1LE0LB_1RC1RE_1RG1RA_0RC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32905711). vm_cast_no_check (eq_refl (Some true)). Qed.
