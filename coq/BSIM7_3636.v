(* BSIM7_3636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855715690448 ops=39931016 p=12 *)
Lemma bsim_3636_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LD_1RF1RG_1LB1RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39931032). vm_cast_no_check (eq_refl (Some true)). Qed.
