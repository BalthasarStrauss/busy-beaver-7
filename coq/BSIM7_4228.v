(* BSIM7_4228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123662071059160 ops=29564986 p=12 *)
Lemma bsim_4228_00 : halts (TM_from_str "1RB0LG_1RC1RG_0RD1RE_0LE1RF_0RF---_0RG1RA_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29565002). vm_cast_no_check (eq_refl (Some true)). Qed.
