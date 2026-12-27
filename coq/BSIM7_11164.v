(* BSIM7_11164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=438307736120951 ops=44377753 p=12 *)
Lemma bsim_11164_00 : halts (TM_from_str "1RB0LC_0LC0RG_1LD0LC_1LE0RD_1LF0LD_1LA0LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44377769). vm_cast_no_check (eq_refl (Some true)). Qed.
