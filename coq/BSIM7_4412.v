(* BSIM7_4412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86942200230 ops=22234116 p=12 *)
Lemma bsim_4412_00 : halts (TM_from_str "1RB0RE_1LC1LB_0RD0LD_0RA1RD_1LE0LF_1LC0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234132). vm_cast_no_check (eq_refl (Some true)). Qed.
