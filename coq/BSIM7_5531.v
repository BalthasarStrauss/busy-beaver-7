(* BSIM7_5531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88806130797 ops=21258813 p=7 *)
Lemma bsim_5531_00 : halts (TM_from_str "1RB0RE_0LC0RD_0LE1LD_1RA1LC_0LF0RF_1RD0LG_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21258829). vm_cast_no_check (eq_refl (Some true)). Qed.
