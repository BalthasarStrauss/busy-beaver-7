(* BSIM7_1104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1814183015 ops=2224256 p=8 *)
Lemma bsim_1104_00 : ~ halts (TM_from_str "1RB1RF_0LC0LG_0LA0LD_1LE1LC_0LF0LB_1RA1RE_---0RF") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2224272). vm_cast_no_check (eq_refl (Some false)). Qed.
