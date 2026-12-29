(* BSIM7_2127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14562050635 ops=8773887 p=4 *)
Lemma bsim_2127_00 : halts (TM_from_str "1RB1RG_1RC1RE_0RD1LA_0RE1RD_1LF1RA_1LC---_1LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 8773903). vm_cast_no_check (eq_refl (Some true)). Qed.
