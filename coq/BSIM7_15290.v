(* BSIM7_15290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57459369212924 ops=20577400 p=12 *)
Lemma bsim_15290_00 : halts (TM_from_str "1RB1RD_1LC1LD_1LA0LC_0LE1RA_0RB0RF_0RE0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20577416). vm_cast_no_check (eq_refl (Some true)). Qed.
