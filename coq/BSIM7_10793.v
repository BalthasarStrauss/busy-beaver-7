(* BSIM7_10793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79457722899 ops=45299325 p=12 *)
Lemma bsim_10793_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RA1LD_1RF1LA_1RG0RC_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45299341). vm_cast_no_check (eq_refl (Some true)). Qed.
