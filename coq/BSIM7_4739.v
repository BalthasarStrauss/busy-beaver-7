(* BSIM7_4739.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30325527926199 ops=35073438 p=12 *)
Lemma bsim_4739_00 : halts (TM_from_str "1RB1LG_1RC0LA_0RD0RB_1LE0RE_1LF1LB_1RG1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073454). vm_cast_no_check (eq_refl (Some true)). Qed.
