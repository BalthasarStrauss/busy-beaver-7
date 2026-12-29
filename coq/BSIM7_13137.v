(* BSIM7_13137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=601158383571206 ops=23197191 p=10 *)
Lemma bsim_13137_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_1LE0RD_1LF0LC_1LG---_1RA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23197207). vm_cast_no_check (eq_refl (Some true)). Qed.
