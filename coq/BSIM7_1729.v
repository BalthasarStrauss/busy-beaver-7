(* BSIM7_1729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84165156462280 ops=25632281 p=7 *)
Lemma bsim_1729_00 : halts (TM_from_str "1RB1RA_1LC1RG_---0LD_0LE1RB_0LF0RD_1LG1LC_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25632297). vm_cast_no_check (eq_refl (Some true)). Qed.
