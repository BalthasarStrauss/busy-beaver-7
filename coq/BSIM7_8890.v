(* BSIM7_8890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16498533503256 ops=40958498 p=8 *)
Lemma bsim_8890_00 : halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LA1LD_0LG1LF_1RD0LE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40958514). vm_cast_no_check (eq_refl (Some true)). Qed.
