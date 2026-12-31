(* BSIM7_18052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2772070979205 ops=21141842 p=7 *)
Lemma bsim_18052_00 : halts (TM_from_str "1RB1LF_1LC1RG_---0LD_1RE0LF_1RD0LD_0LE1LA_1RA0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21141858). vm_cast_no_check (eq_refl (Some true)). Qed.
