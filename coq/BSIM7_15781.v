(* BSIM7_15781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19487767747515 ops=22296263 p=12 *)
Lemma bsim_15781_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD1RF_1LA1LD_1RB0RA_0RA0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296279). vm_cast_no_check (eq_refl (Some true)). Qed.
