(* BSIM7_9058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38183825926 ops=20633694 p=12 *)
Lemma bsim_9058_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1RB_0LA0LB_1RG1RF_0LF0RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20633710). vm_cast_no_check (eq_refl (Some true)). Qed.
