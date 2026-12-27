(* BSIM7_10547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25056557578 ops=21358444 p=10 *)
Lemma bsim_10547_00 : halts (TM_from_str "1RB0RD_1LC1RC_---0LD_0LE0LF_1RF1RB_1RG1LF_1RA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21358460). vm_cast_no_check (eq_refl (Some true)). Qed.
