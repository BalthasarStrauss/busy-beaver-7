(* BSIM7_7840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082543619787 ops=32240983 p=12 *)
Lemma bsim_7840_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LG1RD_0LE1LD_1LF1LC_0RB0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32240999). vm_cast_no_check (eq_refl (Some true)). Qed.
