(* BSIM7_10685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=400508955832786 ops=41393356 p=12 *)
Lemma bsim_10685_00 : halts (TM_from_str "1RB0LC_0LC0RA_1LG1LD_0LE0LA_1LA1RF_1RE1RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41393372). vm_cast_no_check (eq_refl (Some true)). Qed.
