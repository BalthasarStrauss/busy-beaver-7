(* BSIM7_3419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464830363999 ops=39082178 p=12 *)
Lemma bsim_3419_00 : halts (TM_from_str "1RB0RG_0RC1RG_1RD0LF_1LE0LD_0LF0LD_0RG---_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39082194). vm_cast_no_check (eq_refl (Some true)). Qed.
