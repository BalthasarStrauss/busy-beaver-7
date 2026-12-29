(* BSIM7_7437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1460619226079 ops=314951637 p=6 *)
Lemma bsim_7437_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RD_0LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 314951653). vm_cast_no_check (eq_refl (Some true)). Qed.
