(* BSIM7_362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2251800518334258 ops=91856587 p=12 *)
Lemma bsim_362_00 : halts (TM_from_str "1RB1RA_1LC0RG_1RB0LD_0LE0LA_1RE1LF_---0RG_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91856603). vm_cast_no_check (eq_refl (Some true)). Qed.
