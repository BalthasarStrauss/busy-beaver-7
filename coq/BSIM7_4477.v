(* BSIM7_4477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104022912323 ops=31438399 p=12 *)
Lemma bsim_4477_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LE0LD_1RC1RG_---0LF_1LA1RB_0RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.
