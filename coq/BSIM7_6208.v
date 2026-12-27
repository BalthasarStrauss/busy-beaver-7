(* BSIM7_6208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75446731189682 ops=37728445 p=12 *)
Lemma bsim_6208_00 : halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_0RF0RE_1LB0RC_1LG0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37728461). vm_cast_no_check (eq_refl (Some true)). Qed.
