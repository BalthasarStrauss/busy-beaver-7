(* BSIM7_1921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18006119820 ops=27768513 p=12 *)
Lemma bsim_1921_00 : halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA1LG_---1LF_1RF0RA_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27768529). vm_cast_no_check (eq_refl (Some true)). Qed.
