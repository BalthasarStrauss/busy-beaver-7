(* BSIM7_6747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83225296187 ops=31438399 p=12 *)
Lemma bsim_6747_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LE0LD_1RC1RG_---0LF_1LA0LD_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.
