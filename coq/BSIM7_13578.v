(* BSIM7_13578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21678772417140 ops=20197377 p=10 *)
Lemma bsim_13578_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LA1RB_1RA1RE_1LF1RD_0LD0LF_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20197393). vm_cast_no_check (eq_refl (Some true)). Qed.
