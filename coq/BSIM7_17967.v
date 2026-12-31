(* BSIM7_17967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671241748084 ops=20306528 p=12 *)
Lemma bsim_17967_00 : halts (TM_from_str "1RB1RD_1RC1RB_0LA1RF_0RE0LG_0LF1RE_1LD0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
