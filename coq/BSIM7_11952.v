(* BSIM7_11952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7879342975339 ops=22825313 p=4 *)
Lemma bsim_11952_00 : halts (TM_from_str "1RB0RE_1RC1LD_1RD---_1LE1RF_0LG0LD_1LB0RG_1RA1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22825329). vm_cast_no_check (eq_refl (Some true)). Qed.
