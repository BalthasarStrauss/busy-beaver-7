(* BSIM7_2935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546866392671 ops=22329984 p=12 *)
Lemma bsim_2935_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD0RD_1RE1RG_1RB0LF_1LE1LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22330000). vm_cast_no_check (eq_refl (Some true)). Qed.
