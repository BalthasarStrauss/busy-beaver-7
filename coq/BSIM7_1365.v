(* BSIM7_1365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6266157237843 ops=22935996 p=6 *)
Lemma bsim_1365_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LD0LB_0LE0LG_1LA0RA_0RA1RF_0LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22936012). vm_cast_no_check (eq_refl (Some true)). Qed.
