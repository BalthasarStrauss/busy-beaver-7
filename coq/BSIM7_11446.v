(* BSIM7_11446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133079828260 ops=47416140 p=12 *)
Lemma bsim_11446_00 : halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_1RA0LF_1RG1RD_1RD0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47416156). vm_cast_no_check (eq_refl (Some true)). Qed.
