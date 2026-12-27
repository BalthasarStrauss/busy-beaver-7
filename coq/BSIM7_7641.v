(* BSIM7_7641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170597212887 ops=26622201 p=8 *)
Lemma bsim_7641_00 : halts (TM_from_str "1RB---_0RC0LF_1LC0LD_0RE0LG_1RB0LA_1LD1RD_1LB1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26622217). vm_cast_no_check (eq_refl (Some true)). Qed.
