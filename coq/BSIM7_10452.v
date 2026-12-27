(* BSIM7_10452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153971925188 ops=44574450 p=12 *)
Lemma bsim_10452_00 : halts (TM_from_str "1RB1LF_1RC1LD_1RD1RG_1LB1RE_---0RA_0LA1LD_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44574466). vm_cast_no_check (eq_refl (Some true)). Qed.
