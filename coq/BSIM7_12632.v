(* BSIM7_12632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546889694156 ops=22019344 p=12 *)
Lemma bsim_12632_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RB_0LE---_1LA1LE_0LG1LD_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019360). vm_cast_no_check (eq_refl (Some true)). Qed.
