(* BSIM7_10371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=368375465623 ops=44200302 p=5 *)
Lemma bsim_10371_00 : halts (TM_from_str "1RB0LC_1LA1LE_0LD1LF_0RB0RE_1RA1RD_0LG1LB_---1RD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 44200318). vm_cast_no_check (eq_refl (Some true)). Qed.
