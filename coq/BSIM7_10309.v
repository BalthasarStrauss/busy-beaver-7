(* BSIM7_10309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=285824382391 ops=43997598 p=12 *)
Lemma bsim_10309_00 : halts (TM_from_str "1RB---_1LC1RB_0LE0RD_0LG1RE_0RF0LB_1LD1RG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43997614). vm_cast_no_check (eq_refl (Some true)). Qed.
