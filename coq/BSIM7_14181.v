(* BSIM7_14181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013484588917 ops=24311466 p=12 *)
Lemma bsim_14181_00 : halts (TM_from_str "1RB0RE_0RC0LG_0RD1LD_1LE---_0LF1RE_1RA0RF_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24311482). vm_cast_no_check (eq_refl (Some true)). Qed.
