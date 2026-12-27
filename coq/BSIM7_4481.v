(* BSIM7_4481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82906145692182 ops=31930902 p=8 *)
Lemma bsim_4481_00 : halts (TM_from_str "1RB1RG_1LC0RB_0RE0LD_1LE0LA_1RF1LD_---1RA_1LC1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31930918). vm_cast_no_check (eq_refl (Some true)). Qed.
