(* BSIM7_1408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745842939 ops=21075994 p=12 *)
Lemma bsim_1408_00 : halts (TM_from_str "1RB1LE_1LC1LF_1RC0RD_1LA1RD_1LA0LF_0LG0LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
