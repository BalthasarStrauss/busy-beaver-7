(* BSIM7_10690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329853666592647 ops=43335743 p=12 *)
Lemma bsim_10690_00 : halts (TM_from_str "1RB0LE_0RC0RB_1RD0RD_1LA1RB_0LF---_1LG1LA_0LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43335759). vm_cast_no_check (eq_refl (Some true)). Qed.
