(* BSIM7_14336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32197282360 ops=21717830 p=6 *)
Lemma bsim_14336_00 : halts (TM_from_str "1RB1LC_0LA1RE_1LD0LE_0RE1LA_0RF0RB_1RC1RG_---0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21717846). vm_cast_no_check (eq_refl (Some true)). Qed.
