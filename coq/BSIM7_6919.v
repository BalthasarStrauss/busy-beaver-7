(* BSIM7_6919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=643487757569354 ops=37814834 p=12 *)
Lemma bsim_6919_00 : halts (TM_from_str "1RB0LF_0RC0LD_0RD1LA_1LE1RB_1LF---_0LG1LA_1RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37814850). vm_cast_no_check (eq_refl (Some true)). Qed.
