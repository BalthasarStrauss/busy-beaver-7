(* BSIM7_12826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127115485732945 ops=26631651 p=12 *)
Lemma bsim_12826_00 : halts (TM_from_str "1RB0RE_1LC0LB_0LD1LD_1LE0LF_1RA0RE_1RG---_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26631667). vm_cast_no_check (eq_refl (Some true)). Qed.
