(* BSIM7_12938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230648317484 ops=41558234 p=12 *)
Lemma bsim_12938_00 : halts (TM_from_str "1RB1RE_0LC0LA_1LE1LD_0LB1LD_1RA1LF_1RG0LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41558250). vm_cast_no_check (eq_refl (Some true)). Qed.
