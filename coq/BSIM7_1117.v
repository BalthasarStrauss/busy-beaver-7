(* BSIM7_1117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275843064402 ops=20760798 p=12 *)
Lemma bsim_1117_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LG1LD_1RE0LF_1LF0RE_1LB---_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
