(* BSIM7_15767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34986246884749 ops=20838232 p=12 *)
Lemma bsim_15767_00 : halts (TM_from_str "1RB0LD_1LC1LF_1RD1RA_---1RE_1LB0RE_1LE0LG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20838248). vm_cast_no_check (eq_refl (Some true)). Qed.
