(* BSIM7_7884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=321190106551898 ops=33187586 p=12 *)
Lemma bsim_7884_00 : halts (TM_from_str "1RB0RG_1RC1RA_1LD1RE_1RE0LD_0RF0RB_1LD0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33187602). vm_cast_no_check (eq_refl (Some true)). Qed.
