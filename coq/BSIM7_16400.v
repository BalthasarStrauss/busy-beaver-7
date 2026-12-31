(* BSIM7_16400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55250531212 ops=21637887 p=12 *)
Lemma bsim_16400_00 : halts (TM_from_str "1RB1LF_1RC1LC_1LD1RE_0LA1LD_1RG1RA_1RF0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21637903). vm_cast_no_check (eq_refl (Some true)). Qed.
