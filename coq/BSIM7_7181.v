(* BSIM7_7181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=342001553582608 ops=32212191 p=12 *)
Lemma bsim_7181_00 : halts (TM_from_str "1RB0LC_1LC---_0LA1RD_0RF1RE_1RD0LC_1LC1RG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212207). vm_cast_no_check (eq_refl (Some true)). Qed.
