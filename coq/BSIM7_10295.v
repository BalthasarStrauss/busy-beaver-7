(* BSIM7_10295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=334562904453445 ops=43939190 p=9 *)
Lemma bsim_10295_00 : halts (TM_from_str "1RB0LF_1RC---_0LD1RE_0LA1LD_0RE1RA_1RC0RG_1RF1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 43939206). vm_cast_no_check (eq_refl (Some true)). Qed.
