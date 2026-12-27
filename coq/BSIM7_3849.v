(* BSIM7_3849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51569469626 ops=29907451 p=6 *)
Lemma bsim_3849_00 : halts (TM_from_str "1RB0LG_0LC---_1RE1LD_1LC0LA_1RF0RF_1RA0RE_0LD1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29907467). vm_cast_no_check (eq_refl (Some true)). Qed.
