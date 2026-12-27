(* BSIM7_8424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29887375178579 ops=39702491 p=10 *)
Lemma bsim_8424_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_0RF1LE_1LA0LF_1RA0LA_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39702507). vm_cast_no_check (eq_refl (Some true)). Qed.
