(* BSIM7_7490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4980565441684471 ops=356454099 p=12 *)
Lemma bsim_7490_00 : halts (TM_from_str "1RB---_1LC1RG_1LE0LD_0LC1LA_0LF1LC_1RG1LC_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356454115). vm_cast_no_check (eq_refl (Some true)). Qed.
