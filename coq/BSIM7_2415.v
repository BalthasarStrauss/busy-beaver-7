(* BSIM7_2415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58774056259065 ops=33383830 p=12 *)
Lemma bsim_2415_00 : halts (TM_from_str "1RB0LG_1LC0RE_0RB0LD_1LC0LD_1LF1RG_0RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33383846). vm_cast_no_check (eq_refl (Some true)). Qed.
