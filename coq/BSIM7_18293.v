(* BSIM7_18293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86523212514 ops=22478865 p=12 *)
Lemma bsim_18293_00 : halts (TM_from_str "1RB1RE_0LC---_0RE1RD_1LA0RE_1LF1RC_0LG1LC_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478881). vm_cast_no_check (eq_refl (Some true)). Qed.
