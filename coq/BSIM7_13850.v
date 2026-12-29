(* BSIM7_13850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98799552168188 ops=22645162 p=12 *)
Lemma bsim_13850_00 : halts (TM_from_str "1RB0LA_0RC1RC_0RD0LD_0LE1LF_1LA0LC_0RG1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22645178). vm_cast_no_check (eq_refl (Some true)). Qed.
