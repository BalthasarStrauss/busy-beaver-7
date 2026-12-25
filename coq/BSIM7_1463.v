(* BSIM7_1463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135250862021 ops=23722982 p=12 *)
Lemma bsim_1463_00 : halts (TM_from_str "1RB0LC_1LC0LB_1RF1LD_0LE0RB_1LB1RG_1RD0RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23722998). vm_cast_no_check (eq_refl (Some true)). Qed.
