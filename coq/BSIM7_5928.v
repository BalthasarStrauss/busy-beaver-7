(* BSIM7_5928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8155567678794 ops=21733633 p=7 *)
Lemma bsim_5928_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RA1RE_0RD0RF_0RG0RC_---0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21733649). vm_cast_no_check (eq_refl (Some true)). Qed.
