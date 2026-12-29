(* BSIM7_15456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31055513853104 ops=20412524 p=12 *)
Lemma bsim_15456_00 : halts (TM_from_str "1RB1LB_1RC0RD_0LD1RG_---0RE_1LE0LF_1LB0LF_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20412540). vm_cast_no_check (eq_refl (Some true)). Qed.
