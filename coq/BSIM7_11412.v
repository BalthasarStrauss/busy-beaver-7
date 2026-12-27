(* BSIM7_11412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=198211226060953 ops=47280555 p=12 *)
Lemma bsim_11412_00 : halts (TM_from_str "1RB1LB_1LC0RB_0RG0LD_0LE---_0LF0RB_1LA1LD_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47280571). vm_cast_no_check (eq_refl (Some true)). Qed.
