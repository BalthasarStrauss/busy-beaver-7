(* BSIM7_7273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80677037565624 ops=27553267 p=8 *)
Lemma bsim_7273_00 : halts (TM_from_str "1RB1RG_0RC1RD_1LA1LF_1LE0LF_---0LD_1RA0LB_0RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27553283). vm_cast_no_check (eq_refl (Some true)). Qed.
