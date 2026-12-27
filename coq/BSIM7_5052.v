(* BSIM7_5052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39811306574944 ops=32637908 p=8 *)
Lemma bsim_5052_00 : halts (TM_from_str "1RB1RG_1RC0RA_0LD1RA_1LE0RC_1LF0LE_0RA0LC_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32637924). vm_cast_no_check (eq_refl (Some true)). Qed.
