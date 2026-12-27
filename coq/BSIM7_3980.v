(* BSIM7_3980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561199 ops=31002132 p=12 *)
Lemma bsim_3980_00 : halts (TM_from_str "1RB1RD_1LC0LC_1LG1LD_0LE1RF_0RF1LB_1RD1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002148). vm_cast_no_check (eq_refl (Some true)). Qed.
