(* BSIM7_10990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159025959713491 ops=46494856 p=12 *)
Lemma bsim_10990_00 : halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LE0LF_1LF1RE_0RE1LB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46494872). vm_cast_no_check (eq_refl (Some true)). Qed.
