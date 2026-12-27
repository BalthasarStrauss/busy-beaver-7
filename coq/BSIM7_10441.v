(* BSIM7_10441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28151455880 ops=44537960 p=9 *)
Lemma bsim_10441_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RE0LD_0LB1LG_0RA1LF_0LG1RD_---1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44537976). vm_cast_no_check (eq_refl (Some true)). Qed.
