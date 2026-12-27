(* BSIM7_8972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163341608820 ops=41252877 p=12 *)
Lemma bsim_8972_00 : halts (TM_from_str "1RB0LF_1RC1LD_1RD1LC_0LC1RE_1RG1RA_1LD1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41252893). vm_cast_no_check (eq_refl (Some true)). Qed.
