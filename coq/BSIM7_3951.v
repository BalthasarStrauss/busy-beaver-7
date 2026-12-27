(* BSIM7_3951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891309119937 ops=26154512 p=12 *)
Lemma bsim_3951_00 : halts (TM_from_str "1RB1LE_1RC0LF_1RD---_1LD0RE_0RG1RF_1LA1LG_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26154528). vm_cast_no_check (eq_refl (Some true)). Qed.
