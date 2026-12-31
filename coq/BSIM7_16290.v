(* BSIM7_16290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039623034078 ops=21126418 p=12 *)
Lemma bsim_16290_00 : halts (TM_from_str "1RB1RA_0RC0LF_1RD0LF_1LE1RE_1RG1LF_0LB0RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21126434). vm_cast_no_check (eq_refl (Some true)). Qed.
