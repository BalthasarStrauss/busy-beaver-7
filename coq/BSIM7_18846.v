(* BSIM7_18846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43246046270591 ops=25148669 p=7 *)
Lemma bsim_18846_00 : halts (TM_from_str "1RB0LD_0RC1RG_0RD1RF_0LE0LD_1LF1RA_1LA1RE_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25148685). vm_cast_no_check (eq_refl (Some true)). Qed.
