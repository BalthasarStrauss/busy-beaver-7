(* BSIM7_16881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46423777593 ops=23244279 p=9 *)
Lemma bsim_16881_00 : halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1LA0RA_0RD1LF_1LD0LF_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23244295). vm_cast_no_check (eq_refl (Some true)). Qed.
