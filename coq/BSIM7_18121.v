(* BSIM7_18121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6739805399533 ops=21279982 p=10 *)
Lemma bsim_18121_00 : halts (TM_from_str "1RB0LF_1LC1RA_1LA0LD_1RE1LD_0RB0RD_0LG1LC_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21279998). vm_cast_no_check (eq_refl (Some true)). Qed.
