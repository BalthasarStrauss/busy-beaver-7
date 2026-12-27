(* BSIM7_2706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38633035214485 ops=24909434 p=12 *)
Lemma bsim_2706_00 : halts (TM_from_str "1RB0RE_0RC0RG_1LD1RE_0LE---_1RA0LF_1LE1RD_0RF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24909450). vm_cast_no_check (eq_refl (Some true)). Qed.
