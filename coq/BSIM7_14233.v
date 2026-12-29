(* BSIM7_14233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63673143890 ops=21261966 p=8 *)
Lemma bsim_14233_00 : halts (TM_from_str "1RB0LE_1RC0LF_1RD1RF_1LA1RC_0LB1LC_0RB0LG_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261982). vm_cast_no_check (eq_refl (Some true)). Qed.
