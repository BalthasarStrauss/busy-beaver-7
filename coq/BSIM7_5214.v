(* BSIM7_5214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55450462072 ops=22528693 p=12 *)
Lemma bsim_5214_00 : halts (TM_from_str "1RB0RC_1LC1RG_1LE1LD_0RE0LA_0RF0LC_---1RA_1RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22528709). vm_cast_no_check (eq_refl (Some true)). Qed.
