(* BSIM7_16613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913817359655 ops=22466231 p=12 *)
Lemma bsim_16613_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA1LD_0LF1RF_1LA0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22466247). vm_cast_no_check (eq_refl (Some true)). Qed.
