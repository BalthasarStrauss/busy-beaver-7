(* BSIM7_16457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790538738780 ops=20745022 p=8 *)
Lemma bsim_16457_00 : halts (TM_from_str "1RB1RE_1RC0LF_1LD0RG_0LE1LD_1RA0LC_---1LG_1RA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745038). vm_cast_no_check (eq_refl (Some true)). Qed.
