(* BSIM7_4821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1371536416 ops=36521231 p=10 *)
Lemma bsim_4821_00 : ~ halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_1LC0LC_1RD1LF_1RA0RE_---1LB") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 36521247). vm_cast_no_check (eq_refl (Some false)). Qed.
