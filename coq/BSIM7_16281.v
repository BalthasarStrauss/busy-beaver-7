(* BSIM7_16281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979377 ops=21075994 p=12 *)
Lemma bsim_16281_00 : halts (TM_from_str "1RB1RD_1LC0LG_---0RA_1LE1RD_0LG1LF_1LE0LB_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076010). vm_cast_no_check (eq_refl (Some true)). Qed.
