(* BSIM7_1522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1838351882218 ops=20308052 p=10 *)
Lemma bsim_1522_00 : halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1RD1LC_1RA0LC_0RA0RG_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20308068). vm_cast_no_check (eq_refl (Some true)). Qed.
