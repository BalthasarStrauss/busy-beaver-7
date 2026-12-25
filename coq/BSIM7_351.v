(* BSIM7_351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512616330945 ops=48743248 p=12 *)
Lemma bsim_351_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_1RD1LE_---0LF_0LG1LC_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
