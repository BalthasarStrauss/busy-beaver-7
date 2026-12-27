(* BSIM7_11362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89683036780 ops=47007759 p=12 *)
Lemma bsim_11362_00 : halts (TM_from_str "1RB1RD_1LC0RE_1RA1LC_1RA0LE_0RF1LD_1RG1LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007775). vm_cast_no_check (eq_refl (Some true)). Qed.
