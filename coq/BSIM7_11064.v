(* BSIM7_11064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24521152591413 ops=26545707 p=12 *)
Lemma bsim_11064_00 : halts (TM_from_str "1RB0LF_0RC1LG_1RD1RA_1LE0RA_1LB0LD_---0RA_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26545723). vm_cast_no_check (eq_refl (Some true)). Qed.
