(* BSIM7_18594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42320389168444 ops=23753968 p=10 *)
Lemma bsim_18594_00 : halts (TM_from_str "1RB---_0RC0LC_1LD0RG_0LE0RA_0LF0LD_1RF1RD_0RB0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23753984). vm_cast_no_check (eq_refl (Some true)). Qed.
