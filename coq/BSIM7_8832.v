(* BSIM7_8832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=617496584835 ops=40720772 p=5 *)
Lemma bsim_8832_00 : halts (TM_from_str "1RB0LE_0RC0LF_1LD1RG_1LE0RD_1LB1LA_---1LC_0LE1RD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 40720788). vm_cast_no_check (eq_refl (Some true)). Qed.
